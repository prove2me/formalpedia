-- Prove2me | Theorems.hex_8d.hex_c9.Thm_GlobalTheory_LiftPoint_tN_lin
-- name    : GlobalTheory.LiftPoint.tN_lin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:15:37.715763+00:00
-- url     : https://prove2.me/theorems/8dc9b9f5-0a91-5d44-8f6e-80f05eaf435d
-- title:
--   Lift Point: t N lin
-- statement:
--   The Lift Point construction uses the t N lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaLiftHasPointAtLocalisationSamePlace.lean#L66-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaLiftHasPointAtLocalisationSamePlace.lean#L66-L75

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
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc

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

theorem GlobalTheory.LiftPoint.tN_lin (D : D7) (M : MtFam D) (HT : HeckeTied D M) (NL : NormalizedLocalCompatibility D M) {j : ℕ} {w : D.what₂.places.Pl}
    {i : D.nd.Loc} (h : i ∈ D.nd.locs j w) (v : PlE D.host) (k : ℕ) (s : SplitPlace D.host.E)
    (ϖ : s.v.adicCompletion (maximalRealSubfield D.host.E))
    (hvk : GenAt D (D.what₂.places.resChar w) (NL.B.Qc j w) v k) (hc : IsConjPl D.host v s.w)
    (hu : IsUnif D.host.E s.v ϖ) (c : ℂ) (f f' : GAf D.host.E D.R.nV → (M.loc i).wt.W) :
    NG.tN (M.loc i).J s ϖ k (c • f + f') = c • NG.tN (M.loc i).J s ϖ k f + NG.tN (M.loc i).J s ϖ k f' := by sorry
