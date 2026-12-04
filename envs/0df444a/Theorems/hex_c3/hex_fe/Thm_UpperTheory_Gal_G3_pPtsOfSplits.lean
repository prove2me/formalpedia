-- Prove2me | Theorems.hex_c3.hex_fe.Thm_UpperTheory_Gal_G3_pPtsOfSplits
-- name    : UpperTheory.Gal.G3.pPtsOfSplits
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:48:53.4477+00:00
-- url     : https://prove2.me/theorems/c3fe5239-a397-50fa-bc6c-6c0f26d1034f
-- title:
--   G3: p Pts Of Splits
-- statement:
--   The G3 construction uses the p Pts Of Splits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PPtsOfSplits.lean#L31-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PPtsOfSplits.lean#L31-L57

import Definitions.hex_a2.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitsBasic
import Definitions.hex_d0.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PPtsOfSplits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV GlobalTheory.HodgeCoh TensorProduct UpperTheory.Gal.G3
open UpperTheory.Gal.Int.Geo (FEt Cover gen piece IsHEig)
universe u v

theorem UpperTheory.Gal.G3.pPtsOfSplits :
    PtsOfSplits := by sorry
