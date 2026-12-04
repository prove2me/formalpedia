-- Prove2me | Theorems.hex_81.hex_3e.Thm_UpperTheory_Gal_G3_pOpEx
-- name    : UpperTheory.Gal.G3.pOpEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:52:20.668542+00:00
-- url     : https://prove2.me/theorems/813ea9de-30f6-566c-a427-dce7dd38f4a9
-- title:
--   G3: p Op Ex
-- statement:
--   The G3 construction uses the p Op Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/POpEx.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/POpEx.lean#L7-L20

import Definitions.hex_a2.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitsBasic
import Definitions.hex_f1.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_POpEx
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

theorem UpperTheory.Gal.G3.pOpEx :
    OpTr.{u} → OpEx.{u} := by sorry
