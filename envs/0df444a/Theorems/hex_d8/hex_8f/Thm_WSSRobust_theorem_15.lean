-- Prove2me | Theorems.hex_d8.hex_8f.Thm_WSSRobust_theorem_15
-- name    : WSSRobust.theorem_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:08.620345+00:00
-- url     : https://prove2.me/theorems/d88fbca8-a29a-50c8-bd92-5624510319c1
-- title:
--   Theorem 15 (robustness of spectrum estimation for independent non-identical copies): error $\le\varepsilon+\eta(n,d)=\varepsilon+O(d/\sqrt n)$
-- statement:
--   Three conclusions, each for every $d$ (eq. (26)).
--
--   1. For every $n\ge1$, every $\varepsilon\ge0$ and every state $\rho$ on $\mathbb C^d$ with $p=\operatorname{spec}\rho$, $\sup_{E\in\mathcal C^\otimes_\varepsilon}\mathbb E^{E(\rho^{\otimes n})}_{\rm meas}[\tfrac12\|\hat p-p\|_1]\le\varepsilon+\eta(n,d)$, where $\hat p=\lambda/n$. Here $\mathcal C^\otimes_\varepsilon$ is the class of global channels $E=E_1\otimes\cdots\otimes E_n$ with $T(E_i(\rho),\rho)\le\varepsilon$ for every $i$.
--   2. $\eta(n,d)=O(d/\sqrt n)$: there is an absolute constant $C>0$ with $\eta(n,d)\le C\,d/\sqrt n$ for all $n\ge1$ and all $d$.
--   3. Definition 6 holds with $f(\varepsilon)=\varepsilon$ and $g(n,d,\varepsilon)=\eta(n,d)$: conclusion 1 holds, $f(\varepsilon)\to0$ as $\varepsilon\to0$, and $\eta(n,d)\to0$ as $n\to\infty$ for each $d$.
--
--   Differences from the source:
--   - encoding: sup over E ∈ C⊗_ε of E^{E(ρ^{⊗n})}_meas[...] ≤ b → the bound for every family of admissible channels Φ (each IsChannel with T(Φ_i ρ, ρ) ≤ ε); reason: a supremum is ≤ b iff every member is; same instances
--   - reading: ε + η(n,d) = ε + O(d/√n) → one existential absolute constant, quantified before n, d and every other variable; reason: the paper's O(·) is uniform in n and d; an absolute constant is its strongest reading
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Theorem 15, p. 13

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix Topology
open Filter

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Theorem 15 (Robustness of spectrum estimation for independent non-identical copies),
arXiv:2610.03582v3, p. 13, eq. (26). For every `n ≥ 1`, every `ε ≥ 0` and every state `ρ` on
`ℂ^d` (`p = spec ρ`): every admissible global channel `E = E_1 ⊗ ⋯ ⊗ E_n ∈ C⊗_ε`
(`T(E_i(ρ), ρ) ≤ ε`) has `E^{E(ρ^{⊗n})}_meas[½‖p̂ − p‖₁] ≤ ε + η(n, d)` (so the supremum over
`C⊗_ε` is at most `ε + η(n, d)`); `η(n, d) = O(d/√n)` with one absolute constant; hence
Definition 6 holds with `f(ε) = ε` and `g(n, d, ε) = η(n, d)`. -/
theorem theorem_15 :
    (∀ (d n : ℕ), 1 ≤ n → ∀ ε : ℝ, 0 ≤ ε →
      ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ →
      ∀ Φ : Fin n → Superop (Fin d) (Fin d), (∀ i, IsAdmissibleChannel ρ ε (Φ i)) →
        expMeas (channelOutput Φ ρ) (loss (spec ρ)) ≤ ε + eta n d) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n d : ℕ, 1 ≤ n → eta n d ≤ C * d / Real.sqrt n) ∧
    IsRobustWith (fun ε => ε) (fun n d _ => eta n d) := by sorry

end WSSRobust
