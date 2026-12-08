-- Prove2me | Theorems.hex_75.hex_d1.Thm_GaussFlowTest_theorem_F_12
-- name    : GaussFlowTest.theorem_F_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:03.127392+00:00
-- url     : https://prove2.me/theorems/75d14e43-6854-50f2-9660-37688543612d
-- title:
--   Theorem F.12 — mode- and energy-independent bounds: $\ell_B(d_G^2)\le R_{\mathrm{diff},4}\le U_4(d_G^2)$, $\frac49\ell_B(d_G^2)\le R_{G,3}\le U_3(d_G^2)$
-- statement:
--   For every $n$ and every unit $\psi\in F_n$ (no energy bound): $\ell_B(d_G^2)\le R_{\mathrm{diff},4}(\psi)\le U_4(d_G^2)$ (F.77); $\frac49\ell_B(d_G^2)\le\frac49R_{\mathrm{diff},4}(\psi)\le R_{G,3}(\psi)\le U_3(d_G^2)$ (F.78); in particular $R_{\mathrm{diff},4}(\psi)\ge\frac3{32}d_G^2$ and $R_{G,3}(\psi)\ge\frac1{24}d_G^2$ (F.79); and $R_{\mathrm{diff},4}(\psi)=0$ iff $\psi\in G$, $R_{G,3}(\psi)=0$ iff $\psi\in G$.
--
--   Differences from the source:
--   - encoding: Fock space $F_n$ and the families $G,G_0,C$ → $\ell^2(\mathrm{Fin}\,n\to\mathbb N)$ and the published `GaussTesting.Gb`, `Gb0`, `Coh` (all phases, no energy bound); reason: same objects
--   - encoding: Haar averages of copy rotations $\Gamma(I_n\otimes O)$ → the projectors onto the vectors unchanged by the rotations, written through Bargmann functions ($F(z)\mapsto F(zO)$); reason: the Haar average of a unitary representation is the projector onto its fixed vectors ((C.10), (F.11)-(F.12)); Bargmann functions determine vectors
-- source:
--   arXiv:2609.40270v1, Theorem F.12, p. 77

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Theorem F.12** (full Gaussian distance bounds), arXiv:2609.40270v1, p. 77.
For every `n` and every unit `ψ ∈ F_n` (no energy bound), the four-copy difference-output test and the
three-copy test satisfy `ℓ_B(d_G²) ≤ R_{diff,4}(ψ) ≤ U₄(d_G²)` (F.77),
`(4/9)ℓ_B(d_G²) ≤ (4/9)R_{diff,4}(ψ) ≤ R_{G,3}(ψ) ≤ U₃(d_G²)` (F.78), in particular
`R_{diff,4}(ψ) ≥ (3/32)d_G²` and `R_{G,3}(ψ) ≥ d_G²/24` (F.79); both tests have zero rejection
exactly on `G`. -/
theorem theorem_F_12 (n : ℕ) (ψ : Ell2 (Fin n → ℕ)) (hψ : ‖ψ‖ = 1) :
    (ellB (distTo ψ (Gb n) ^ 2) ≤ Rdiff4 ψ ∧ Rdiff4 ψ ≤ Uq 4 (distTo ψ (Gb n) ^ 2)) ∧
    (4 / 9 * ellB (distTo ψ (Gb n) ^ 2) ≤ 4 / 9 * Rdiff4 ψ ∧
      4 / 9 * Rdiff4 ψ ≤ rejProb (testGq n 3) ψ ∧
      rejProb (testGq n 3) ψ ≤ Uq 3 (distTo ψ (Gb n) ^ 2)) ∧
    (3 / 32 * distTo ψ (Gb n) ^ 2 ≤ Rdiff4 ψ ∧ distTo ψ (Gb n) ^ 2 / 24 ≤ rejProb (testGq n 3) ψ) ∧
    ((Rdiff4 ψ = 0 ↔ ψ ∈ Gb n) ∧ (rejProb (testGq n 3) ψ = 0 ↔ ψ ∈ Gb n)) := by sorry

end GaussFlowTest
