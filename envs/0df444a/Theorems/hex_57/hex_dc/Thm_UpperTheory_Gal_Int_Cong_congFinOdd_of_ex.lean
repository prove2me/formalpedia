-- Prove2me | Theorems.hex_57.hex_dc.Thm_UpperTheory_Gal_Int_Cong_congFinOdd_of_ex
-- name    : UpperTheory.Gal.Int.Cong.congFinOdd_of_ex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T02:17:58.303634+00:00
-- url     : https://prove2.me/theorems/57dc73ff-b19b-54f6-ac63-43e8e20c4b1e
-- title:
--   Cong: cong Fin Odd of ex
-- statement:
--   The Cong construction uses the cong Fin Odd of ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/CongruenceOddLevel/CongFinOddOfLvLac.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/CongruenceOddLevel/CongFinOddOfLvLac.lean#L15-L15

import Definitions.hex_8b.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_NotApartOfOverPair
import Definitions.hex_4c.hex_54.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_ExistsEllType
import Definitions.hex_cf.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearIndependentSimulEigen
import Definitions.hex_b5.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_CongFinOddOfLvLac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.CongW
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Cong

theorem UpperTheory.Gal.Int.Cong.congFinOdd_of_ex (H : WtLacEx) : CongFinOdd := by sorry
