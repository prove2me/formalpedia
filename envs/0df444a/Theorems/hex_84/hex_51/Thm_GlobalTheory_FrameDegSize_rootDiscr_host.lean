-- Prove2me | Theorems.hex_84.hex_51.Thm_GlobalTheory_FrameDegSize_rootDiscr_host
-- name    : GlobalTheory.FrameDegSize.rootDiscr_host
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:39:07.279558+00:00
-- url     : https://prove2.me/theorems/8451f763-0562-5671-9456-058b954af678
-- title:
--   Frame Deg Size: root Discr host
-- statement:
--   The Frame Deg Size construction uses the root Discr host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfSubMulLogOmLe.lean#L73-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfSubMulLogOmLe.lean#L73-L75

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfSubMulLogOmLe
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.FrameDegSize

theorem GlobalTheory.FrameDegSize.rootDiscr_host (D : Formalism.BasicNotions.D7) : rootDiscr D.host.E = D.host.rdE := by sorry
