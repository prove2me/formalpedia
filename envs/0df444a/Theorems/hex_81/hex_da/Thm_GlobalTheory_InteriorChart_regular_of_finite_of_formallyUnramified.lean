-- Prove2me | Theorems.hex_81.hex_da.Thm_GlobalTheory_InteriorChart_regular_of_finite_of_formallyUnramified
-- name    : GlobalTheory.InteriorChart.regular_of_finite_of_formallyUnramified
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:32:45.253911+00:00
-- url     : https://prove2.me/theorems/81dac7f1-c476-502e-a1cf-cb3842fcf03c
-- title:
--   Interior Chart: regular of finite of formally Unramified
-- statement:
--   The Interior Chart construction uses the regular of finite of formally Unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularOfFiniteOfFormallyUnramified.lean#L47-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularOfFiniteOfFormallyUnramified.lean#L47-L64

import Mathlib
import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_8b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsEtaleCompletionCompOpenImmersion
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSharpGen
import Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
import Definitions.hex_c0.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnramifiedExtensionGroupLiftStatement
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_67.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkSpecializesCompatRingMap
import Definitions.hex_56.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRegularLocalRingAdicCompletion
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_15.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompleteLocalEtaleNeighbourhood
import Definitions.hex_85.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeConditionsCoverModels
import Definitions.hex_01.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularOfFiniteOfFormallyUnramified
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc
open ReciprocityTheory.AnForm.R
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.InteriorChart

theorem GlobalTheory.InteriorChart.regular_of_finite_of_formallyUnramified {A B : Type} [CommRing A] [CommRing B] [IsRegularLocalRing A]
    [IsLocalRing B] (ρ : A →+* B) [IsLocalHom ρ] (hi : Function.Injective ρ) (hfin : ρ.Finite)
    (hu : ρ.FormallyUnramified) :
    (maximalIdeal A).map ρ = maximalIdeal B ∧ IsRegularLocalRing B ∧ ρ.Flat := by sorry
