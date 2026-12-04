-- Prove2me | Theorems.hex_91.hex_60.Thm_GlobalTheory_PsCo_Pc3_stR
-- name    : GlobalTheory.PsCo.Pc3.stR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:41:36.70363+00:00
-- url     : https://prove2.me/theorems/9160c24e-0731-5a63-a924-fbd122673c42
-- title:
--   Pc3: st R
-- statement:
--   The Pc3 construction uses the st R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StR.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StR.lean#L9-L12

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_5d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagBlockNormContInvStatement
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompactStatement
import Definitions.hex_0f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPseudoUnitaryOffDiagNormSublevelStatement
import Definitions.hex_f0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3

theorem GlobalTheory.PsCo.Pc3.stR : StR := by sorry
