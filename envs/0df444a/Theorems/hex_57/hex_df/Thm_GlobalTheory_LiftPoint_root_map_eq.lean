-- Prove2me | Theorems.hex_57.hex_df.Thm_GlobalTheory_LiftPoint_root_map_eq
-- name    : GlobalTheory.LiftPoint.root_map_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:22:08.129855+00:00
-- url     : https://prove2.me/theorems/57df0213-b57b-5d09-afbd-ed4aef11b21f
-- title:
--   Lift Point: root map eq
-- statement:
--   The Lift Point construction uses the root map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaLiftHasPointAtLocalisationSamePlace.lean#L24-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaLiftHasPointAtLocalisationSamePlace.lean#L24-L64

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_56.hex_38.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStdB
import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f7.hex_a7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverPoly
import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_5f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffMonicPolySum
import Definitions.hex_34.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComplexHeckeEigenvectorDescendsToCoefficientFiel
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatum
import Definitions.hex_ce.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevelStatement
import Definitions.hex_71.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalHeckeScalarOnTypeSpacesAllPlacesStatement
import Definitions.hex_10.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OrthKerEqRangeAdjoint
import Definitions.hex_a6.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftHasPointAtLocalisationSamePlace
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.LiftPoint

theorem GlobalTheory.LiftPoint.root_map_eq {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (htop : ⨆ μ, f.maxGenEigenspace μ = ⊤) {C : Type} [Field C] (φ : K →+* C) (c : C)
    (hc : (f.charpoly.map φ).IsRoot c) : ∃ μ, f.maxGenEigenspace μ ≠ ⊥ ∧ φ μ = c := by sorry
