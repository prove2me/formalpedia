-- Prove2me | Theorems.hex_7a.hex_11.Thm_P2M_GlobalTheory_MassLink_sqrt_d_pos__936c84dd511a
-- name    : P2M_GlobalTheory_MassLink_sqrt_d_pos__936c84dd511a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:36:13.876905+00:00
-- url     : https://prove2.me/theorems/7a1109d9-e956-5e1e-b123-a4a376ac959b
-- title:
--   P2 M Global Theory Mass Link sqrt d pos  936c84dd511a: P2 M Global Theory Mass Link sqrt d pos  936c84dd511a
-- statement:
--   The P2 M Global Theory Mass Link sqrt d pos  936c84dd511a construction uses the P2 M Global Theory Mass Link sqrt d pos  936c84dd511a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeFromConjugateComplement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeFromConjugateComplement.lean#L10-L11

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_3a.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeFromConjugateComplement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.MassLink

theorem P2M_GlobalTheory_MassLink_sqrt_d_pos__936c84dd511a (D : D7) : 0 < Real.sqrt D.host.d := by sorry

alias «GlobalTheory».«MassLink».«sqrt_d_pos'» := P2M_GlobalTheory_MassLink_sqrt_d_pos__936c84dd511a
