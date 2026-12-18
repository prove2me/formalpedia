-- Prove2me | Theorems.hex_70.hex_42.Thm_FoxmanQFT_corollary_4_23
-- name    : FoxmanQFT.corollary_4_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:09.813414+00:00
-- url     : https://prove2.me/theorems/7042b13c-2d70-573e-8b9a-4bd3cd29ca00
-- title:
--   Corollary 4.23 — Gram-matrix comparison for the diagram algebras
-- statement:
--   There is an absolute constant $C$ such that the following holds. Let $A\in\{P_n(d),P_{n-1/2}(d),B_n(d),B_{r,s}(d)\}$ with $d$ in the semisimple range, $\mathcal B(A)$ its scaled diagram basis, a Fourier basis in the orthogonal form, and $F(A)=\{E^\rho_{ij}/\sqrt{m_\rho}\}$. Then
--
--   1. $G_0(\mathcal B(A))=G^{\mathrm{op}}_{\mathbf S}(F(A))=I$ (4.19);
--   2. $\|G^{\mathrm{op}}_{\mathbf S}(\mathcal B(A))/d^n-I\|_\infty\le d^{-1/2}|A|$ (4.20);
--   3. if $d\ge1$ and $d^{-1/2}|A|\le1/2$, then $\|d^n\,G_0(F(A))-I\|_\infty\le C\,d^{-1/2}|A|$ (4.21).
--
--   It is the step from the Schur inner product to the computational inner product behind Corollaries 4.24 and 4.25.
--
--   Differences from the source:
--   - reading: O(d^{−1/2}|A|) in (4.21) → C d^{−1/2}|A| with an absolute C, under d^{−1/2}|A| ≤ 1/2; reason: Lemma A.4 needs ε < 1; the regime of Section 4.5
--   - encoding: F(A) = {E/√m_ρ} → the identity G^op_S(F(A)) = I asserted when every m_ρ > 0; reason: F(A) is defined only then; in the regime of (4.21) the Schur representation is faithful
--   - encoding: d^{−1/2} in (4.20) and (4.21) → (4.20) and (4.21) asserted for d ≥ 1; reason: d^{−1/2} is undefined at d = 0 (possible only for B_{0,0}, B_{0,1}); in Lean 1/√0 = 0 would make the regime hypothesis of (4.21) hold vacuously there
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Corollary 4.23, p. 29

import Definitions.hex_2d.hex_e7.Def_FoxmanQFT_Diagrams

namespace FoxmanQFT

open SemisimpleQFT

/-- Corollary 4.23 (arXiv:2605.05337v2, p. 29). There is an absolute constant `C` such that for
`A ∈ {P_n(d), P_{n-1/2}(d), B_n(d), B_{r,s}(d)}` (with `d` in the semisimple range), its scaled
diagram basis `B(A)` and a Fourier basis in the orthogonal form, with
`F(A) = {E^ρ_{ij}/√m_ρ}` the Fourier basis rescaled by the Schur multiplicities:
1. (4.19) `G_0(B(A)) = I`, and `G^op_S(F(A)) = I` (when every `m_ρ > 0`, so that `F(A)` is defined);
2. (4.20) `‖G^op_S(B(A))/d^n - I‖_∞ ≤ d^{-1/2} |A|` (for `d ≥ 1`);
3. (4.21) `‖d^n G_0(F(A)) - I‖_∞ ≤ C d^{-1/2} |A|` whenever `d ≥ 1` and `d^{-1/2} |A| ≤ 1/2`. -/
theorem corollary_4_23 :
    ∃ C : ℝ, ∀ (n d : ℕ) (S : Set (Diagram n)) (Λ J : Type) [Fintype J] [DecidableEq J]
      (F : FourierData (diagramAlgebra S d) Λ J),
      IsStdFamily n d S → IsOrthogonalForm F →
        compGramBasis S d = 1 ∧
        ((∀ i : J, 0 < schurMult F i) → schurGramFourier F = 1) ∧
        (0 < d → QAlgorithms.specNorm ((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) • schurGramBasis S d - 1) ≤
          (Nat.card S : ℝ) / Real.sqrt d) ∧
        (0 < d → (Nat.card S : ℝ) / Real.sqrt d ≤ 1 / 2 →
          QAlgorithms.specNorm ((((d : ℝ) ^ n : ℝ) : ℂ) • compGramFourier F - 1) ≤
            C * (Nat.card S : ℝ) / Real.sqrt d) := by sorry

end FoxmanQFT
