-- Prove2me | Theorems.hex_5d.hex_d8.Thm_GaussFlowTest_theorem_F_7
-- name    : GaussFlowTest.theorem_F_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:42:29.208288+00:00
-- url     : https://prove2.me/theorems/5dd8b6bb-d3c0-573c-aff7-6ce021a68cd7
-- title:
--   Theorem F.7 — $\ell_{1/8}(d_{G_0}^2)\le R_{G_0,2}\le U_2(d_{G_0}^2)$, $\ell_{1/4}(d_C^2)\le R_{C,2}\le U_2(d_C^2)$, $R_\Omega=d_{\{\Omega\}}^2$
-- statement:
--   For every $n$ and every unit $\psi\in F_n$ (no photon-number, energy, parity or first-moment promise): $\ell_{1/8}(d_{G_0}(\psi)^2)\le R_{G_0,2}(\psi)\le U_2(d_{G_0}(\psi)^2)$ (F.34), $\ell_{1/4}(d_C(\psi)^2)\le R_{C,2}(\psi)\le U_2(d_C(\psi)^2)$ (F.35), and the one-copy vacuum test has $R_\Omega(\psi)=1-|\langle\Omega,\psi\rangle|^2=d_{\{\Omega\}}(\psi)^2$ (F.36).
--
--   Differences from the source:
--   - encoding: Fock space $F_n$ and the families $G,G_0,C$ → $\ell^2(\mathrm{Fin}\,n\to\mathbb N)$ and the published `GaussTesting.Gb`, `Gb0`, `Coh` (all phases, no energy bound); reason: same objects
--   - encoding: Haar averages of copy rotations $\Gamma(I_n\otimes O)$ → the projectors onto the vectors unchanged by the rotations, written through Bargmann functions ($F(z)\mapsto F(zO)$); reason: the Haar average of a unitary representation is the projector onto its fixed vectors ((C.10), (F.11)-(F.12)); Bargmann functions determine vectors
--   - encoding: the family $\{\Omega\}$ → the phases $e^{i\theta}\Omega$ (families include global phases, Table I); reason: same distance
-- source:
--   arXiv:2609.40270v1, Theorem F.7, p. 71

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Theorem F.7** (centered and coherent distance bounds), arXiv:2609.40270v1, p. 71.
Every unit `ψ ∈ F_n` (no photon-number, energy, parity or first-moment promise) satisfies
`ℓ_{1/8}(d_{G0}²) ≤ R_{G0,2}(ψ) ≤ U₂(d_{G0}²)` (F.34) and `ℓ_{1/4}(d_C²) ≤ R_{C,2}(ψ) ≤ U₂(d_C²)` (F.35);
the one-copy vacuum test has `R_Ω(ψ) = 1 − |⟨Ω, ψ⟩|² = d_{{Ω}}(ψ)²` (F.36). -/
theorem theorem_F_7 (n : ℕ) (ψ : Ell2 (Fin n → ℕ)) (hψ : ‖ψ‖ = 1) :
    ellK (1 / 8) (distTo ψ (Gb0 n) ^ 2) ≤ rejProb (testG0q n 2) ψ ∧
      rejProb (testG0q n 2) ψ ≤ Uq 2 (distTo ψ (Gb0 n) ^ 2) ∧
    ellK (1 / 4) (distTo ψ (Coh n) ^ 2) ≤ rejProb (testCq n 2) ψ ∧
      rejProb (testCq n 2) ψ ≤ Uq 2 (distTo ψ (Coh n) ^ 2) ∧
    rejProb ((Submodule.span ℂ {tpow 1 (bvac n)}).closure) ψ = 1 - ‖inner ℂ (bvac n) ψ‖ ^ 2 ∧
    1 - ‖inner ℂ (bvac n) ψ‖ ^ 2 = distTo ψ (phaseOrbit (bvac n)) ^ 2 := by sorry

end GaussFlowTest
