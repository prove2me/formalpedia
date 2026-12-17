-- Prove2me | Theorems.hex_57.hex_b7.Thm_GlobalTheory_T_admissibleChernForm_prod_grassmannianBasisCopies
-- name    : GlobalTheory.T.admissibleChernForm_prod_grassmannianBasisCopies
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:24:34.955663+00:00
-- url     : https://prove2.me/theorems/57b7cf73-cd22-571b-8e8b-e084e3accd3a
-- title:
--   T: admissible Chern Form prod grassmannian Basis Copies
-- statement:
--   The T construction uses the admissible Chern Form prod grassmannian Basis Copies property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleChernFormProdGrassmannianBasisCopiesStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleChernFormProdGrassmannianBasisCopiesStatement.lean#L9-L10

import Mathlib
import Definitions.hex_8a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleChernFormProdGrassmannianBasisCopies
import Mathlib
import Definitions.hex_78.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RenVar
import Definitions.hex_4b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleChernFormProdGrassmannianBasisCopiesStatement
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.admissibleChernForm_prod_grassmannianBasisCopies : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (g : GlobalTheory.AllWt.Psi H → MvPolynomial (Bool × ℕ) ℝ), (∀ τ, g τ ∈ GlobalTheory.GrassTop.basis Dw.p Dw.q) → ∀ Θ : MvPolynomial ((E →+* ℂ) × ℕ) ℝ →ₗ[ℝ] ℝ, GlobalTheory.Schubert.admitted H Dw Θ → Θ (∏ τ, GlobalTheory.GrassTop.ren τ (g τ)) = (if ∀ τ, g τ = X (true, Dw.p) ^ Dw.q then (-1 : ℝ) ^ (Dw.p * Dw.q * Fintype.card (GlobalTheory.AllWt.Psi H)) else 0) * Θ (GlobalTheory.LieBase.pointPoly H Dw) := by sorry
