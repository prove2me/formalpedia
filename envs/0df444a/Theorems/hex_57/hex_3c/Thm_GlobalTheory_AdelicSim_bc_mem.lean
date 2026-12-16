-- Prove2me | Theorems.hex_57.hex_3c.Thm_GlobalTheory_AdelicSim_bc_mem
-- name    : GlobalTheory.AdelicSim.bc_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:14:45.453224+00:00
-- url     : https://prove2.me/theorems/573c8cef-2c25-5318-ba16-6b44b849e6dd
-- title:
--   Adelic Sim: bc mem
-- statement:
--   The Adelic Sim construction uses the bc mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudeActionAdelicLattice.lean#L137-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudeActionAdelicLattice.lean#L137-L146

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Definitions.hex_d0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdeleLimitCompatibleIntSystemStatement
import Definitions.hex_ce.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleAwayFromPEqZeroOfDivisibleCoprimeStatement
import Definitions.hex_32.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseAdeleAwayFromPOfUnitCongruencesStatement
import Definitions.hex_90.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfDivisibleInLattice
import Definitions.hex_9c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicEndomorphismLattice
import Definitions.hex_6d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleInverseSystemLatticeMapsStatement
import Definitions.hex_3a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGroupAlgebraActionOfCommuteOrderStatement
import Definitions.hex_99.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicGroupAlgebraActionInjectiveStatement
import Definitions.hex_2a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfPairingVanishes
import Definitions.hex_1f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairingAdjointInvolution
import Definitions.hex_a4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePairingIntegral
import Definitions.hex_00.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeActionAdelicLattice
import Theorems.hex_4c.hex_e6.Thm_Formalism_UG_P_bc_mem
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AdelicSim
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.AdelicSim.bc_mem (D : Datum p) (b : D.O) {v : AfP p ⊗[ℚ] VQ D} (hv : v ∈ LaHat D) :
    (actQ D b).baseChange (AfP p) v ∈ LaHat D := by sorry
