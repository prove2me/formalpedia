-- Prove2me | Theorems.hex_63.hex_c2.Thm_UpperTheory_Gal_W2_Wit_Sys_coe_smul
-- name    : UpperTheory.Gal.W2.Wit.Sys.coe_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:56:23.739292+00:00
-- url     : https://prove2.me/theorems/63c23648-18bd-5026-806c-e39b97a6d899
-- title:
--   Sys: coe smul
-- statement:
--   The Sys construction uses the coe smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/WitSys.lean#L100-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/WitSys.lean#L100-L100

import Definitions.hex_b7.hex_46.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_IsCoordA
import Definitions.hex_00.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeActionAdelicLattice
import Definitions.hex_1a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoprimeNsmulEndomorphismPreservesCompletio
import Definitions.hex_a7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmul
import Definitions.hex_d7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromP
import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.W2 UpperTheory.Gal.W2.Wit
variable {p : ℕ} [Fact p.Prime]
open UpperTheory.Gal.W2.Wit.Sys
variable {D : Datum p} (X : Sys D)

theorem UpperTheory.Gal.W2.Wit.Sys.coe_smul (c : D.O) (w : X.lat) : ((c • w : X.lat) : VQ D) = actQ D c w := by sorry
