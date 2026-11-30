-- Prove2me | Theorems.hex_93.hex_5a.Thm_ScalablePassiveQRAM_Device_branch_separation
-- name    : ScalablePassiveQRAM.Device.branch_separation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:05.058124+00:00
-- url     : https://prove2.me/theorems/935a5722-aa96-52d1-8aba-1821b387370a
-- title:
--   Lemma 7: branch separation for arbitrary outside configurations
-- statement:
--   Lemma 7 (two-address separation), stated configuration by configuration.
--
--   Fix $n\ge1$, $\Omega,\Delta\in\mathbb R$, an address $x$, a bus value $b$ and a step $0\le j\le L$. Let $u$ be any computational-basis configuration of all physical qubits that is vacant on the footprint $F_x$ and on the $2(n+1)$ root ports. Write $\mathrm{br}_k(v)$ for the configuration that agrees with the ideal history $|\Phi_k(x,b,D_v)\rangle$ on the root ports and on $F_x$ (where $D_v$ is the memory content of $v$) and agrees with $v$ everywhere else. Then
--
--   1. $H\,|\mathrm{br}_j(u)\rangle = J_{j+1}|\mathrm{br}_{j+1}(u)\rangle + J_j|\mathrm{br}_{j-1}(u)\rangle + \sum_v \langle v|H|u\rangle\,|\mathrm{br}_j(v)\rangle$, with the boundary terms omitted at $j=L$ and $j=0$ respectively;
--   2. every $v$ with $\langle v|H|u\rangle\ne0$ is again vacant on $F_x$ and on the ports and has the same memory as $u$;
--   3. $P\,|\mathrm{br}_j(u)\rangle=\big((n+2)\Delta+\langle u|P|u\rangle\big)|\mathrm{br}_j(u)\rangle$.
--
--   In words: on the span of the branch histories tensored with arbitrary outside configurations, $H=H_{\rm br,x}\otimes I+I\otimes H_{\rm out}$ and $K=(H_{\rm br,x}+(n+2)\Delta)\otimes I+I\otimes K_{\rm out}$, where the outside operator is the restriction of the Hamiltonian to branch-vacant configurations, the same for every address (equations (54)–(57)).
--
--   **Formalization Note** The couplings are `coupling n Ω j` $=J_{j+1}$ (zero-based layer index); matrix elements $\langle v|H|u\rangle$ are `hamiltonian n Ω v u`.
-- source:
--   Jain, Dalzell, Hann, Scalable Passive QRAM, STOC 2027 submission #129, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/129.pdf, Lemma 7 (54)-(57) and its proof, pp.27-28

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance branch_separationDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance branch_separationDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

/-- Lemma 7 (branch separation) at the level of computational-basis configurations, with an
arbitrary outside configuration `u` (vacant on the footprint of `x` and on the ports). The branch
part of `br k u` is the ideal history at step `k` (with the memory of `u`); outside it equals `u`. -/
theorem branch_separation (n : ℕ) (hn : 1 ≤ n) (Ω Δ : ℝ) (x : Address n) (b : Bool)
    (u : Basis n) (hu : ∀ q ∈ footprint n x, u q = false) (hp : ∀ q : Ports n, u (.inl q) = false)
    (j : ℕ) (hj : j ≤ length n) :
    let br : ℕ → Basis n → Basis n := fun k v q =>
      if (∃ p, q = Sum.inl p) ∨ q ∈ footprint n x then
        historyConfig n k x b (fun a => v (memoryQ n a)) q else v q
    hamiltonian n Ω *ᵥ ket (br j u) =
      (if j < length n then (coupling n Ω j : ℂ) • ket (br (j+1) u) else 0) +
      (if 0 < j then (coupling n Ω (j-1) : ℂ) • ket (br (j-1) u) else 0) +
      ∑ v : Basis n, hamiltonian n Ω v u • ket (br j v) ∧
    (∀ v : Basis n, hamiltonian n Ω v u ≠ 0 →
      (∀ q ∈ footprint n x, v q = false) ∧ (∀ q : Ports n, v (.inl q) = false) ∧
      ∀ a, v (memoryQ n a) = u (memoryQ n a)) ∧
    pinning n Δ *ᵥ ket (br j u) =
      ((((n+2 : ℕ) : ℝ)*Δ : ℝ) : ℂ) • ket (br j u) + pinning n Δ u u • ket (br j u) := by sorry

end ScalablePassiveQRAM.Device
