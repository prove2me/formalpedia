-- Prove2me | Theorems.hex_ac.hex_d6.Thm_UpperTheory_V_Af_Rs_kerDiff
-- name    : UpperTheory.V.Af.Rs.kerDiff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:29:45.637765+00:00
-- url     : https://prove2.me/theorems/acd622a0-3c6e-548d-ae1a-f332db193d82
-- title:
--   Rs: ker Diff
-- statement:
--   The Rs construction uses the ker Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AutomorphicRankinSelberg/KerDiff.lean#L175-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AutomorphicRankinSelberg/KerDiff.lean#L175-L232

import Definitions.hex_76.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_StripInt
import Definitions.hex_d9.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_KerDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Set
open UpperTheory.V.Af.Rs

theorem UpperTheory.V.Af.Rs.kerDiff :
    UpperTheory.V.Af.Rs.KerDiff := by sorry
