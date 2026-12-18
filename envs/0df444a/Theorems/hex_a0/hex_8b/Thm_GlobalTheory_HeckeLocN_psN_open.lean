-- Prove2me | Theorems.hex_a0.hex_8b.Thm_GlobalTheory_HeckeLocN_psN_open
-- name    : GlobalTheory.HeckeLocN.psN_open
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T09:51:10.149527+00:00
-- url     : https://prove2.me/theorems/a08bfa5f-91c6-5dfd-aa3a-f012edeef4e4
-- title:
--   Hecke Loc N: ps N open
-- statement:
--   The Hecke Loc N construction uses the ps N open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideRationalEigenData.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideRationalEigenData.lean#L96-L97

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_8e.hex_d4.Def_Formalism_LocalToGlobal_NumberFieldFamilies_IsLocalizedOfSpan
import Definitions.hex_20.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptySpec
import Definitions.hex_77.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeGeneratorPlacesOutsideLevelOfStableStatement
import Definitions.hex_aa.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateSplitPlaceAndUniformizerStatement
import Definitions.hex_7f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefficientLinearLiftDoubleCosetOperatorsStatement
import Definitions.hex_d7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftedHeckeOperatorsAtGeneratorsCommuteStatement
import Definitions.hex_66.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicFiniteExtContainingAllHeckeEigenvalueStatement
import Definitions.hex_a8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicFiniteExtContainingCoeffFieldAndNumbeStatement
import Definitions.hex_6b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalBridgesAtPlacesOverResidueCharOfLargeCoeffStatement
import Definitions.hex_bd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistRingMapLargeCoefficientRingsStatement
import Definitions.hex_de.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeStandardFactsOnLocalisationBaseStatement
import Definitions.hex_23.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalLocalisationSpaceAllStatement
import Definitions.hex_cd.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistCharacterValuesIntegralUnitsAtPlaceStatement
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistConductorsOverRealPlacesAndConjStableStatement
import Definitions.hex_a0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypePrimePlacesIsSplitPlaceStatement
import Definitions.hex_24.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalisationHeckeRingIsLocalRingStatement
import Definitions.hex_89.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeOperatorIntegralOnLatticeAtTwistedPlacesStatement
import Definitions.hex_5e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceDoubleCosetOperatorSemisimpleTypeSpaceStatement
import Definitions.hex_69.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeOperatorsOnLocalisationSpaceSemisimpleStatement
import Definitions.hex_74.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeRingActsFaithfullyOnLocalisedLatticeStatement
import Definitions.hex_d1.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeRingActsOnLatticeAsOperatorsStatement
import Definitions.hex_cb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeEigenspaceNeBotEveryLocalisationPointStatement
import Definitions.hex_f7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeBaseChangeFreeOverLocalisationCoeffRingStatement
import Definitions.hex_9e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistCharacterRamifiedAtConductorTrivialAboveLStatement
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalisationGaloisCharacterContinuousStatement
import Definitions.hex_b1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideRationalEigenData
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
noncomputable section
open GlobalTheory GlobalTheory.HeckeLocN
set_option synthInstance.maxHeartbeats 400000
variable {D : D7} {C : NChoice D} {X : CoefIn D.what₂} {ψ0 : D.what₂.places.Pl → (G D.host.E D.nd.Om →* (D.what₂.LL)ˣ)}
  (hψ0 : ∀ w g, C.embW w ((ψ0 w g : (D.what₂.LL)ˣ) : D.what₂.LL) =
    algebraMap (C.Oe w) (FractionRing (C.Oe w)) (algebraMap (D.ntw.Ok (C.twI w) (C.k' w)) (C.Oe w)
      ((C.psi' w (D.ntw.art (C.twI w) (C.Q w) g) : (D.ntw.Ok (C.twI w) (C.k' w))ˣ) : D.ntw.Ok (C.twI w) (C.k' w))))
  (hP : PsiInt X ψ0) (j : ℕ) (w : D.what₂.places.Pl)
include hψ0

theorem GlobalTheory.HeckeLocN.psN_open : IsOpen ((psN X ψ0 hP j w).ker : Set (G D.host.E D.nd.Om)) := by sorry
