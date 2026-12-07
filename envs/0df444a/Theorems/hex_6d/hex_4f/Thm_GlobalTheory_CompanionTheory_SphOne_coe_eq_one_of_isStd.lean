-- Prove2me | Theorems.hex_6d.hex_4f.Thm_GlobalTheory_CompanionTheory_SphOne_coe_eq_one_of_isStd
-- name    : GlobalTheory.CompanionTheory.SphOne.coe_eq_one_of_isStd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:48:10.414793+00:00
-- url     : https://prove2.me/theorems/6d4fbb83-2699-5987-a020-76a8db1c2234
-- title:
--   Sph One: coe eq one of is Std
-- statement:
--   The Sph One construction uses the coe eq one of is Std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalFirst.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalFirst.lean#L13-L21

import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Definitions.hex_e0.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalFirst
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
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphOne

theorem GlobalTheory.CompanionTheory.SphOne.coe_eq_one_of_isStd {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ψ : AddChar F Circle} (hψ : IsStd ψ) :
    ∀ x ∈ 𝒪[F], (Circle.coeHom.compAddChar ψ) x = 1 := by sorry
