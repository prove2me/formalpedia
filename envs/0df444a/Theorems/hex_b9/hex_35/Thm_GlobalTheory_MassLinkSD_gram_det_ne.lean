-- Prove2me | Theorems.hex_b9.hex_35.Thm_GlobalTheory_MassLinkSD_gram_det_ne
-- name    : GlobalTheory.MassLinkSD.gram_det_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T18:49:52.402243+00:00
-- url     : https://prove2.me/theorems/b935ef37-e9fd-5a09-a565-1761ef6facb9
-- title:
--   Mass Link SD: gram det ne
-- statement:
--   The Mass Link SD construction uses the gram det ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualLatticeOfLevelClass.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualLatticeOfLevelClass.lean#L16-L32

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_cc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeOfLevelClass
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_16.hex_60.Thm_GlobalTheory_Member_Inhab_gram_det_ne
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.MassLinkSD
open Formalism.BasicNotions.TH Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.MassLinkSD.gram_det_ne {D : D7} (V : HSp D) : V.gram.det ≠ 0 := by sorry
