-- Prove2me | Theorems.hex_d1.hex_ae.Thm_PositivityTheory_CW_MatrixActionLinear_actM_add
-- name    : PositivityTheory.CW.MatrixActionLinear.actM_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:06:08.060655+00:00
-- url     : https://prove2.me/theorems/d1ae57b1-a950-5f4f-98bc-6968eff3485c
-- title:
--   Matrix Action Linear: act M add
-- statement:
--   The Matrix Action Linear construction uses the act M add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/HilbertSchmidtSqEq.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/HilbertSchmidtSqEq.lean#L13-L15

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

theorem PositivityTheory.CW.MatrixActionLinear.actM_add (A : Fin n → Fin n → Module.End ℂ M) (X Y : Mx n) : actM A (X + Y) = actM A X + actM A Y := by sorry
