-- Prove2me | Theorems.hex_81.hex_b4.Thm_GlobalTheory_PeriodFormEdge_psiIn_mono
-- name    : GlobalTheory.PeriodFormEdge.psiIn_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:19:34.028289+00:00
-- url     : https://prove2.me/theorems/81b45792-1fba-573a-9ff1-bb1df7f3ac97
-- title:
--   Period Form Edge: psi In mono
-- statement:
--   The Period Form Edge construction uses the psi In mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/BetaAtClosedPoint.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/BetaAtClosedPoint.lean#L12-L15

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PeriodFormEdge
open ReciprocityTheory.ChartRestriction.G.Out Formalism.L2.Pj IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]

theorem GlobalTheory.PeriodFormEdge.psiIn_mono (D : DegPre R) (χ : D.X) {I J : Ideal R} (hIJ : I ≤ J) (h : D.PsiIn χ I) : D.PsiIn χ J := by sorry
