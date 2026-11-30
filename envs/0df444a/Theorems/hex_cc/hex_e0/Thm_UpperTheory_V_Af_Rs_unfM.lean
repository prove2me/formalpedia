-- Prove2me | Theorems.hex_cc.hex_e0.Thm_UpperTheory_V_Af_Rs_unfM
-- name    : UpperTheory.V.Af.Rs.unfM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:34:04.011697+00:00
-- url     : https://prove2.me/theorems/cce05aca-9b70-4c4b-9e8a-2979f0ce2f7d
-- title:
--   Rs: unf M
-- statement:
--   The Rs construction uses the unf M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AutomorphicRankinSelberg/UnfMMp.lean#L12-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AutomorphicRankinSelberg/UnfMMp.lean#L12-L59

import Definitions.hex_76.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_StripInt
import Definitions.hex_de.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_UnfMMp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set UpperHalfPlane
open scoped MatrixGroups ENNReal

theorem UpperTheory.V.Af.Rs.unfM :
    UpperTheory.V.Af.Rs.FdFin → UpperTheory.V.Af.Rs.FdCount → UpperTheory.V.Af.Rs.UnfM := by sorry
