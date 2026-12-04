-- Prove2me | Theorems.hex_83.hex_72.Thm_GlobalTheory_SchurExt_AdBridge_isUnit_of_parts
-- name    : GlobalTheory.SchurExt.AdBridge.isUnit_of_parts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:32:19.336325+00:00
-- url     : https://prove2.me/theorems/837255a9-6028-5a28-a0b9-f0d298f20e1b
-- title:
--   Ad Bridge: is Unit of parts
-- statement:
--   The Ad Bridge construction uses the is Unit of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LogIdealSupportFinite.lean#L119-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LogIdealSupportFinite.lean#L119-L122

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_8e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LowerUnipotentConjBlockFormulas
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LogIdealSupportFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.AdBridge
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.SchurExt.AdBridge.isUnit_of_parts {x : Ad E} (h1 : IsUnit (pInf E x)) (h2 : IsUnit (pFin E x)) : IsUnit x := by sorry
