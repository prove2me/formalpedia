-- Prove2me | Theorems.hex_a8.hex_62.Thm_PositivityTheory_CW_MatrixActionLinear_actM_smul
-- name    : PositivityTheory.CW.MatrixActionLinear.actM_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:05:06.565818+00:00
-- url     : https://prove2.me/theorems/a8620aef-3832-589b-b7be-5cf9d1c948a1
-- title:
--   Matrix Action Linear: act M smul
-- statement:
--   The Matrix Action Linear construction uses the act M smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/HilbertSchmidtSqEq.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/HilbertSchmidtSqEq.lean#L17-L19

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e9.hex_78.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_HilbertSchmidtSqEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open ReciprocityTheory.ChartRestriction.DS (actM casimirK)
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.MatrixActionLinear
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]

theorem PositivityTheory.CW.MatrixActionLinear.actM_smul (A : Fin n → Fin n → Module.End ℂ M) (c : ℂ) (X : Mx n) : actM A (c • X) = c • actM A X := by sorry
