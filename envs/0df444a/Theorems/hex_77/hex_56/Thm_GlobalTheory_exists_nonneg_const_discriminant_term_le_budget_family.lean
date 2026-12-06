-- Prove2me | Theorems.hex_77.hex_56.Thm_GlobalTheory_exists_nonneg_const_discriminant_term_le_budget_family
-- name    : GlobalTheory.exists_nonneg_const_discriminant_term_le_budget_family
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:47:54.991103+00:00
-- url     : https://prove2.me/theorems/77562c40-195d-5c06-a88b-89878e9cb639
-- title:
--   Global Theory: exists nonneg const discriminant term le budget family
-- statement:
--   The Global Theory construction uses the exists nonneg const discriminant term le budget family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonnegConstDiscriminantTermLeBudgetFamilyA.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonnegConstDiscriminantTermLeBudgetFamilyA.lean#L10-L19

import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_a8.hex_7b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLbud
import Definitions.hex_5d.hex_70.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesP
import Definitions.hex_ba.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonnegConstDiscriminantTermLeBudgetFamilyA
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory

theorem GlobalTheory.exists_nonneg_const_discriminant_term_le_budget_family : ∀ {eps : ℝ} (Fm : FamP eps), 0 < eps → eps < 1 / 52 → TuSize Fm → DGamSize Fm →
    ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x, x0 ≤ x → ∀ hx : Fm.x1 < x, ∀ i : Fm.Ix x,
      Formalism.MainNotions.WeightDegreeSizes.StabiliserLogBound (Fm.D x i) (Fm.L x i) C := by sorry
