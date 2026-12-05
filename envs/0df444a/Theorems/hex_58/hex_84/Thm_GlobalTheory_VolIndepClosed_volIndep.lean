-- Prove2me | Theorems.hex_58.hex_84.Thm_GlobalTheory_VolIndepClosed_volIndep
-- name    : GlobalTheory.VolIndepClosed.volIndep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:07:55.662486+00:00
-- url     : https://prove2.me/theorems/5884a68e-25c3-55cf-9619-7a9508fda1a5
-- title:
--   Vol Indep Closed: vol Indep
-- statement:
--   The Vol Indep Closed construction uses the vol Indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/VolIndep.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/VolIndep.lean#L8-L9

import Mathlib
import Definitions.hex_76.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IsometryTransportFrames
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFundamentalDomainIffImageHA
import Definitions.hex_87.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFundamentalDomainMap
import Definitions.hex_d3.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.VolIndepClosed

theorem GlobalTheory.VolIndepClosed.volIndep (D : Formalism.BasicNotions.D7) : GlobalTheory.IndefiniteRowSideFullHecke.IsometryTransportFrames.VolIndep D := by sorry
