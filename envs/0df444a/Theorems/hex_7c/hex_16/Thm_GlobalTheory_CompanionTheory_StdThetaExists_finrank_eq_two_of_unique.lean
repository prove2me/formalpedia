-- Prove2me | Theorems.hex_7c.hex_16.Thm_GlobalTheory_CompanionTheory_StdThetaExists_finrank_eq_two_of_unique
-- name    : GlobalTheory.CompanionTheory.StdThetaExists.finrank_eq_two_of_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:54.005481+00:00
-- url     : https://prove2.me/theorems/7c1686cd-f850-5243-bbc2-a69a0d5f768f
-- title:
--   Std Theta Exists: finrank eq two of unique
-- statement:
--   The Std Theta Exists construction uses the finrank eq two of unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalBoundNumberField.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalBoundNumberField.lean#L15-L23

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_7a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GluePlaces
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_c1.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalBoundNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdThetaExists
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.StdThetaExists.finrank_eq_two_of_unique (h2 : Module.finrank ℚ K = 2) (v : Pl) (w : PlK K)
    [i : w.asIdeal.LiesOver v.asIdeal] (hu : ∀ w' : PlK K, w'.asIdeal.LiesOver v.asIdeal → w' = w) :
    Module.finrank (Qv v) (Kv K w) = 2 := by sorry
