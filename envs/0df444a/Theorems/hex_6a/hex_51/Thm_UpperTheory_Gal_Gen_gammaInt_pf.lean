-- Prove2me | Theorems.hex_6a.hex_51.Thm_UpperTheory_Gal_Gen_gammaInt_pf
-- name    : UpperTheory.Gal.Gen.gammaInt_pf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:52:17.121088+00:00
-- url     : https://prove2.me/theorems/6a5193db-1d38-599d-aeb1-ce5e24d4f000
-- title:
--   Gen: gamma Int pf
-- statement:
--   The Gen construction uses the gamma Int pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/GammaInt.lean#L14-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/GammaInt.lean#L14-L61

import Definitions.hex_a8.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_StLocB
import Definitions.hex_b8.hex_1e.Def_GroundTheory_AutomorphicForms_Cartan
import Definitions.hex_c2.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_GammaInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical UpperTheory.Gal.Gen

theorem UpperTheory.Gal.Gen.gammaInt_pf :
    UpperTheory.Gal.Gen.RInt → UpperTheory.Gal.Gen.DensCont → UpperTheory.Gal.Gen.GammaInt := by sorry
