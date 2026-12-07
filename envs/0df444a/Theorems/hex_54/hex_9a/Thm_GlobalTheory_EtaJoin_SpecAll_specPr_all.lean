-- Prove2me | Theorems.hex_54.hex_9a.Thm_GlobalTheory_EtaJoin_SpecAll_specPr_all
-- name    : GlobalTheory.EtaJoin.SpecAll.specPr_all
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:34:50.453689+00:00
-- url     : https://prove2.me/theorems/549a5ed6-0bb4-58d5-b7eb-97aef0015db5
-- title:
--   Spec All: spec Pr all
-- statement:
--   The Spec All construction uses the spec Pr all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodPartProjectorSpectralAtEveryLocalisation.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodPartProjectorSpectralAtEveryLocalisation.lean#L17-L27

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatum
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecPrOfZSpecTypeTie
import Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionToPointEigenspacesStatement
import Definitions.hex_10.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OrthKerEqRangeAdjoint
import Definitions.hex_d0.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EveryHeckeRowGoodAtGoodPointLocalisationStatement
import Definitions.hex_71.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalHeckeScalarOnTypeSpacesAllPlacesStatement
import Definitions.hex_4e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GramClassVacuumCombinationOrbitSumModLowerStatement
import Definitions.hex_1e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodPartProjectorSpectralAtEveryLocalisation
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
open GlobalTheory GlobalTheory.EtaJoin GlobalTheory.EtaJoin.SpecAll

theorem GlobalTheory.EtaJoin.SpecAll.specPr_all : ∀ (D : D7) (M : MtFam D), HeckeTied D M → HeckeRational D M → AVTied D M →
    ∀ Tn : NormalizedLocalCompatibility D M, HeckeStdTw Tn.B → (∀ i : D.nd.Loc, ClassSum (M.loc i)) →
    (∀ i : D.nd.Loc, ThetaCut D (D.nd.mu i) (D.nd.j i)) → D.nd.EigSpan → Rows.IsotInternal D.what₂ →
    SumRepresentations.Conclusion42 D → SumRepresentations.ConclusionZ D → GoodFTAll D → ∀ i, SpecPr D i := by sorry
