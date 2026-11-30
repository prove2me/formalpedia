-- Prove2me | Theorems.hex_8c.hex_0f.Thm_UpperTheory_Gal_crystallineComparison_joinAbs_of
-- name    : UpperTheory.Gal.crystallineComparison.joinAbs_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:55.178192+00:00
-- url     : https://prove2.me/theorems/8c0f9b5e-6be7-44ac-9afe-2cd736a2ee9e
-- title:
--   crystalline Comparison: join Abs of
-- statement:
--   The crystalline Comparison construction uses the join Abs of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PJoinAbs.lean#L6-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PJoinAbs.lean#L6-L28

import Mathlib
import Definitions.hex_e0.hex_52.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_DinvExact
import Definitions.hex_90.hex_fa.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PJoinAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module
open UpperTheory.Gal.crystallineComparison

theorem UpperTheory.Gal.crystallineComparison.joinAbs_of :
    NilEmb → NilSubq → NilOfAnn → AnnSub → AnnExt → AdmExact → JoinAbs := by sorry
