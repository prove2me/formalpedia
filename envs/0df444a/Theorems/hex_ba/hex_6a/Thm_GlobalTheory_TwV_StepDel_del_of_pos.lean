-- Prove2me | Theorems.hex_ba.hex_6a.Thm_GlobalTheory_TwV_StepDel_del_of_pos
-- name    : GlobalTheory.TwV.StepDel.del_of_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T12:03:55.089886+00:00
-- url     : https://prove2.me/theorems/ba6a7788-34ff-5f48-bada-1c460718b202
-- title:
--   Step Del: del of pos
-- statement:
--   The Step Del construction uses the del of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteFrameValuesPositiveSteps.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteFrameValuesPositiveSteps.lean#L10-L12

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_f8.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteFrameValuesAllStepsLtMStatement
import Definitions.hex_61.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteFrameValuesPositiveSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.StepDel

theorem GlobalTheory.TwV.StepDel.del_of_pos : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => J.Dict std → S.Pair → S.Pos → S.Law → ∀ j, 1 ≤ j → j < D.R.m → S.Del j) := by sorry
