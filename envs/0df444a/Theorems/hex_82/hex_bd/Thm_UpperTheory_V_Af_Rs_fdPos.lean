-- Prove2me | Theorems.hex_82.hex_bd.Thm_UpperTheory_V_Af_Rs_fdPos
-- name    : UpperTheory.V.Af.Rs.fdPos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:28:18.595105+00:00
-- url     : https://prove2.me/theorems/82bde98a-9702-5a05-94e7-42a7e23a491f
-- title:
--   Rs: fd Pos
-- statement:
--   The Rs construction uses the fd Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AutomorphicRankinSelberg/VolumeOpenPosUpperHalfPlane.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AutomorphicRankinSelberg/VolumeOpenPosUpperHalfPlane.lean#L23-L34

import Definitions.hex_76.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_StripInt
import Definitions.hex_1d.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_VolumeOpenPosUpperHalfPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open MeasureTheory Set UpperHalfPlane

theorem UpperTheory.V.Af.Rs.fdPos :
    UpperTheory.V.Af.Rs.VolMap → UpperTheory.V.Af.Rs.FdPos := by sorry
