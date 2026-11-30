-- Prove2me | Theorems.hex_79.hex_03.Thm_UpperTheory_Gal_Gen_rInt_pf
-- name    : UpperTheory.Gal.Gen.rInt_pf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:52:42.851666+00:00
-- url     : https://prove2.me/theorems/7903cf79-9279-5b65-8a39-820f3be2fd14
-- title:
--   Gen: r Int pf
-- statement:
--   The Gen construction uses the r Int pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/RIntPf.lean#L5-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/RIntPf.lean#L5-L39

import Definitions.hex_a8.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_StLocB
import Definitions.hex_57.hex_37.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_RIntPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical UpperTheory.Gal.Gen

theorem UpperTheory.Gal.Gen.rInt_pf :
    UpperTheory.Gal.Gen.InjAE → UpperTheory.Gal.Gen.RDens → UpperTheory.Gal.Gen.HalfInt → UpperTheory.Gal.Gen.DensCont → UpperTheory.Gal.Gen.RInt := by sorry
