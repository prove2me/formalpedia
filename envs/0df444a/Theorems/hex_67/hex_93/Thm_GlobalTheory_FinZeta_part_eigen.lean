-- Prove2me | Theorems.hex_67.hex_93.Thm_GlobalTheory_FinZeta_part_eigen
-- name    : GlobalTheory.FinZeta.part_eigen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:35:32.190486+00:00
-- url     : https://prove2.me/theorems/6793ea9b-793d-550a-8a94-a0741306800c
-- title:
--   Fin Zeta: part eigen
-- statement:
--   The Fin Zeta construction uses the part eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteZetaIntegralThetaLiftEqPartialLValue.lean#L62-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteZetaIntegralThetaLiftEqPartialLValue.lean#L62-L68

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsParamFunVIffIsSysParamDOfLevel
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_1f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumCosetsEulerProductStatement
import Definitions.hex_e1.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumCosetsSmallerLevelRelIndexMulStatement
import Definitions.hex_5f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BoundedAutomorphicRightTranslationUnitarisableBoStatement
import Definitions.hex_87.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSatakeParametersBoundedEigenfunctionStatement
import Definitions.hex_d1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumLocalSphericalZetaUnramifiedStatement
import Definitions.hex_f9.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalZetaSumsAbsolutelyConvergentUniformStatement
import Definitions.hex_54.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasProdLocalTwistedLFactorDivUnitaryLocalFactorStatement
import Definitions.hex_10.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DatumLevelHyperspecialOffFinitePlacesStatement
import Definitions.hex_ad.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrincipalLevelRelIndexLiftLevelEqCardStatement
import Definitions.hex_a3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatedThetaCharactersRestrictionRamificationStatement
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilMatrixCoefficientVacuaUnramifiedPlaceStatement
import Definitions.hex_43.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorKeepsLatticeVacuumOfTrivialAtStatement
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelFiniteDatumIsSchwartzBruhatHalfStatement
import Definitions.hex_74.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelVectorFiniteDatumIsThetaVacuumOffStatement
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteLevelDatumVectorTransformsByLevelCharacterStatement
import Definitions.hex_c9.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemLevelOfLevelDatumNeZeroTranslateStatement
import Definitions.hex_2e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTranslateOrthogonalOfSupportMovedOffStatement
import Definitions.hex_0d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteZetaIntegralThetaLiftEqPartialLValue
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinZeta
variable {D : D7}

theorem GlobalTheory.FinZeta.part_eigen {V : HSp D} {S : D.what₂.Tau → SPar} {θ : InfFam D} {M : DSModel V S} {J : Set (GA D V)} {χ : GA D V → ℂ}
    {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))} {c : HeightOneSpectrum (𝓞 D.host.E) → List ℤ → ℂ} {U : MMap M}
    (hU : U ∈ partFull θ M J χ Sb c) (x : M.Vec) (w d R) (h : Hecke₂ V J χ Sb w d R) :
    heckeLin V R (U x) = c w d • U x := by sorry
