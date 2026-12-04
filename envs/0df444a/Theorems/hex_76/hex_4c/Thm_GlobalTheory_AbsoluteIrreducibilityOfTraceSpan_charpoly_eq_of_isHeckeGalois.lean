-- Prove2me | Theorems.hex_76.hex_4c.Thm_GlobalTheory_AbsoluteIrreducibilityOfTraceSpan_charpoly_eq_of_isHeckeGalois
-- name    : GlobalTheory.AbsoluteIrreducibilityOfTraceSpan.charpoly_eq_of_isHeckeGalois
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:56:43.617038+00:00
-- url     : https://prove2.me/theorems/764c9f03-299c-501d-a14a-0172de3a30dc
-- title:
--   Absolute Irreducibility Of Trace Span: charpoly eq of is Hecke Galois
-- statement:
--   The Absolute Irreducibility Of Trace Span construction uses the charpoly eq of is Hecke Galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDecompositionSetting.lean#L88-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDecompositionSetting.lean#L88-L114

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleDistinctConstituents
import Definitions.hex_93.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointGaloisRepsConjugateOverFractionField
import Definitions.hex_9e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqBotOrTopOfSpanEqTop
import Definitions.hex_9d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualAbsIrredGoodPointOfResidualIrred
import Definitions.hex_15.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompositionSetting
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
open GlobalTheory GlobalTheory.AbsoluteIrreducibilityOfTraceSpan
open GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices

theorem GlobalTheory.AbsoluteIrreducibilityOfTraceSpan.charpoly_eq_of_isHeckeGalois (hC : GlobalTheory.TwSys.Cheb) (D : D7) (i : D.nd.Loc)
    (rep : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (hr : GoodR D.nd i rep) (π : D.nd.X i)
    (r0 : GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)) (hr0 : IsHeckeGalois D.nd i π r0) (g : GE D.nd) :
    (mat (rep π) g).charpoly = (mat r0 g).charpoly := by sorry
