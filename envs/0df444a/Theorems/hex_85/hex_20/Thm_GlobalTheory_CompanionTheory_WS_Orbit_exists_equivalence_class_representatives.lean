-- Prove2me | Theorems.hex_85.hex_20.Thm_GlobalTheory_CompanionTheory_WS_Orbit_exists_equivalence_class_representatives
-- name    : GlobalTheory.CompanionTheory.WS.Orbit.exists_equivalence_class_representatives
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:10:39.054318+00:00
-- url     : https://prove2.me/theorems/8520b57b-c9f4-55d3-b02a-8a8cfbbbdada
-- title:
--   Orbit: exists equivalence class representatives
-- statement:
--   The Orbit construction uses the exists equivalence class representatives property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeAnnulusCosetDecomposition.lean#L74-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeAnnulusCosetDecomposition.lean#L74-L102

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_72.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeAnnulusCosetDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS GlobalTheory.CompanionTheory.WS.Orbit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.WS.Orbit.exists_equivalence_class_representatives {α : Type} (R : α → α → Prop) (hr : ∀ a, R a a)
    (hs : ∀ a b, R a b → R b a) (ht : ∀ a b c, R a b → R b c → R a c) (T : Finset α) :
    ∃ s : Finset α, (∀ t ∈ s, t ∈ T) ∧ (∀ t ∈ T, ∃ t' ∈ s, R t t') ∧
      ∀ t ∈ s, ∀ t' ∈ s, R t t' → t = t' := by sorry
