-- Prove2me | Theorems.hex_69.hex_e8.Thm_GlobalTheory_MaxCuspCheck_premises_model
-- name    : GlobalTheory.MaxCuspCheck.premises_model
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:51:00.903033+00:00
-- url     : https://prove2.me/theorems/69e85e67-c112-5076-8d4a-5bcd75771a4b
-- title:
--   Max Cusp Check: premises model
-- statement:
--   The Max Cusp Check construction uses the premises model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ExistsExpoScalar.lean#L112-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ExistsExpoScalar.lean#L112-L123

import Mathlib
import Definitions.hex_1e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermitianMatrixRealizesCuspCoords
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaxCuspKilledCoefficientEqZero
import Definitions.hex_a6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaxCuspMemCuspFormsOfKilledCoefZero
import Definitions.hex_30.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ArithmeticGroupCuspCentreLattice
import Definitions.hex_da.hex_3f.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TransvMemZGam
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsExpoScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj.FJ Formalism.L2.Pj.QAt
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MaxCuspCheck
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r ρ : ℕ}

theorem GlobalTheory.MaxCuspCheck.premises_model : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E)
    (X : Data E 2), X.dom.Nonempty ∧ (∃ ξ, X.IsIso ξ) ∧
    (∀ ξ, X.IsIso ξ → ∃ cu : CuspFD X 1, ξ ∈ Submodule.span E (Set.range cu.e)) ∧
    (∀ cu : CuspFD X 1, ∃ bs, IsZBasis X cu bs) ∧
    (∀ γ ∈ X.Γ, X.χ 0 γ = 1) ∧
    ∃ (cu : CuspFD X 1) (χ χ' : Matrix (Fin 1) (Fin 1) E), IsExpoFD X cu χ ∧ KilledFD X cu χ 0 ∧
      IsExpoFD X cu χ' ∧ ¬ KilledFD X cu χ' 0 := by sorry
