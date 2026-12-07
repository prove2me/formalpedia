-- Prove2me | Theorems.hex_51.hex_db.Thm_GlobalTheory_CompanionTheory_BaseChangeFunctionalEquation_algebraMap_bijective
-- name    : GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation.algebraMap_bijective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:52:10.755691+00:00
-- url     : https://prove2.me/theorems/51db08c6-32ec-5e6d-8e10-e51518b3290f
-- title:
--   Base Change Functional Equation: algebra Map bijective
-- statement:
--   The Base Change Functional Equation construction uses the algebra Map bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LFunctionEquationGlobal.lean#L96-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LFunctionEquationGlobal.lean#L96-L101

import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Mathlib
import Definitions.hex_65.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GammaFactorTransportRingEquiv
import Definitions.hex_2a.hex_2b.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteCoord
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation.algebraMap_bijective (v : Pl) (w : PlK K) [w.asIdeal.LiesOver v.asIdeal]
    (h1 : Module.finrank (Qv v) (Kv K w) = 1) : Function.Bijective (algebraMap (Qv v) (Kv K w)) := by sorry
