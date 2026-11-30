-- Prove2me | Theorems.hex_6a.hex_59.Thm_Formalism_MainNotions_BridgeLemma_gdd_neg
-- name    : Formalism.MainNotions.BridgeLemma.gdd_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:59:38.565307+00:00
-- url     : https://prove2.me/theorems/6a595c5f-ef2e-58e8-bcca-b70ced03713a
-- title:
--   Bridge Lemma: gdd neg
-- statement:
--   The Bridge Lemma construction uses the gdd neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L633-L635
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L633-L635

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.MainNotions.BridgeLemma.gdd_neg (a b : ℤ) : gdd (D := D) (-a) (-b) = (gdd (D := D) a b)⁻¹ := by sorry
