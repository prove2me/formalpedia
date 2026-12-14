-- Prove2me | Theorems.hex_a0.hex_16.Thm_DCPSim_proposition_11
-- name    : DCPSim.proposition_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:29.969977+00:00
-- url     : https://prove2.me/theorems/a0167d79-afae-579c-923c-d7375f7df0a4
-- title:
--   Proposition 11 — $\Delta_{e_a}q(x)=E(x\oplus e_a)=-E(x)$ on $S$, read off a stabilizer $\delta^*X(e_a)$
-- statement:
--   Let $\psi=e^{i\theta}|S|^{-1/2}\sum_{x\in S}\omega_8^{q(x)}|x\rangle$ be a 3PP state with $S=x_0\oplus V$, let $G$ be a DCP-stabilizer group of $\psi$, and let $g=\delta^*X(e_a)\in G$ with $\delta^*$ diagonal, $\delta^*|x\rangle=\omega_8^{E(x)}|x\rangle$ (Section V C). Then for every $x\in S$, $\Delta_{e_a}q(x)=E(x\oplus e_a)=-E(x)\pmod 8$.
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
--   - reading: setting of Section V C (ψ with DCP-stabilizer group G, g = δ*X(e_a) ∈ G, δ* diagonal with phases ω_8^{E(x)}) → these are hypotheses of the item; δ* = diag(ω_8^{E(x)}); reason: Proposition 11's sentence refers to that setting (PDF 15)
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Proposition 11, p. 15

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly
import Definitions.hex_65.hex_5c.Def_DCPSim_State3PP

namespace DCPSim

/-- arXiv:2610.06811v1, Proposition 11, p. 15. Let `ψ` be a 3PP state, up to global phase
`|S|^{-1/2}∑_{x ∈ S} ω₈^{q(x)}|x⟩` with `S = x₀ ⊕ V`, let `G` be a DCP-stabilizer group of `ψ`, and
let `g = δ* X(e_a) ∈ G` with `δ*` diagonal, `δ*|x⟩ = ω₈^{E(x)}|x⟩`. Then for every `x ∈ S`,
`Δ_{e_a}q(x) = E(x ⊕ e_a) = −E(x) (mod 8)`. -/
theorem proposition_11 {n : ℕ} (ψ : Bits n → ℂ) (S : AffineSubspace (ZMod 2) (Bits n))
    (q : Bits n → ZMod 8) (hrep : IsPPRep ψ S q) (G : Subgroup (Mat n)ˣ)
    (hG : IsDCPStabGroup G ψ) (a : Fin n) (E : Bits n → ZMod 8) (g : (Mat n)ˣ) (hg : g ∈ G)
    (hgform : (g : Mat n) = Matrix.diagonal (fun x => w8 (E x)) * Xs (eb a)) :
    ∀ x ∈ S, dderiv (eb a) q x = E (x + eb a) ∧ dderiv (eb a) q x = -E x := by sorry

end DCPSim
