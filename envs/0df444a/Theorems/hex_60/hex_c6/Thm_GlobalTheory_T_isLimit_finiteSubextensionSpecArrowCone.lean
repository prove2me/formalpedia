-- Prove2me | Theorems.hex_60.hex_c6.Thm_GlobalTheory_T_isLimit_finiteSubextensionSpecArrowCone
-- name    : GlobalTheory.T.isLimit_finiteSubextensionSpecArrowCone
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T00:30:34.486721+00:00
-- url     : https://prove2.me/theorems/60c6ba32-2b28-5366-a18b-9e1f1633fe68
-- title:
--   T: is Limit finite Subextension Spec Arrow Cone
-- statement:
--   The T construction uses the is Limit finite Subextension Spec Arrow Cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLimitFiniteSubextensionSpecArrowConeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLimitFiniteSubextensionSpecArrowConeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ef.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLimitFiniteSubextensionSpecArrowCone
import Mathlib
import Definitions.hex_07.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingCocone
import Definitions.hex_93.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLimitFiniteSubextensionSpecArrowConeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isLimit_finiteSubextensionSpecArrowCone : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω], IsColimit (GlobalTheory.SepCech.ringCocone K Ω) → Nonempty (IsLimit (Arrow.leftFunc.mapCone (GlobalTheory.SepCech.arrCone K Ω))) := by sorry
