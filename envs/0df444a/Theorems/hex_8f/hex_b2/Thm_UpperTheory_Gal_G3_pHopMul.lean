-- Prove2me | Theorems.hex_8f.hex_b2.Thm_UpperTheory_Gal_G3_pHopMul
-- name    : UpperTheory.Gal.G3.pHopMul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:45.178371+00:00
-- url     : https://prove2.me/theorems/8fb228e3-2cd1-5faa-ad8c-dd8d2a0cb27b
-- title:
--   G3: p Hop Mul
-- statement:
--   The G3 construction uses the p Hop Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PHopMul.lean#L86-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PHopMul.lean#L86-L129

import Definitions.hex_a2.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitsBasic
import Definitions.hex_de.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PHopMul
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

theorem UpperTheory.Gal.G3.pHopMul :
    FnRing → HopDeep.{u} → HopEx.{u} → HopMul.{u} := by sorry
