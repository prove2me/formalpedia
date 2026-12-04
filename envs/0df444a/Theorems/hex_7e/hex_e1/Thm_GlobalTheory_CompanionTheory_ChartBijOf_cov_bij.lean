-- Prove2me | Theorems.hex_7e.hex_e1.Thm_GlobalTheory_CompanionTheory_ChartBijOf_cov_bij
-- name    : GlobalTheory.CompanionTheory.ChartBijOf.cov_bij
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:19:20.460176+00:00
-- url     : https://prove2.me/theorems/7ee1f7ee-85bd-51ba-a95a-deb3381bc34e
-- title:
--   Chart Bij Of: cov bij
-- statement:
--   The Chart Bij Of construction uses the cov bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIsLocalizationAway.lean#L81-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIsLocalizationAway.lean#L81-L109

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Definitions.hex_dd.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsLocalizationAway
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R) {Q : ObjectProperty C} (hQ : Cosieve Q)

theorem GlobalTheory.CompanionTheory.ChartBijOf.cov_bij (hL : OneLow) (hR : OneRes) {ι : Type} [DecidableEq ι] (U : ι → ObjectProperty C)
    (hD : (covSy F U hQ).Desc) (a : ℕ) (P : PM.{0} R ι) (hP : P.Ex)
    (Wp : Finset ι → ObjectProperty C) (hW : ∀ S, S.Nonempty → capU U S = Wp S)
    (V₀ : ObjectProperty C) (hV : capU U ∅ ≤ V₀) (hZ : ∀ n, Function.Bijective ((RC.res F hQ hV).mapH n))
    (hWV : ∀ S, S.Nonempty → Wp S ≤ V₀) (hWle : ∀ S T, S ⊆ T → S.Nonempty → T.Nonempty → Wp T ≤ Wp S)
    (hOne : ∀ S, S.Nonempty → ∀ j, j ≠ a → Subsingleton ((RC F (Wp S) hQ).H j))
    (E : ∀ S : Finset ι, S.Nonempty → (P.M S ≃ₗ[R] (RC F (Wp S) hQ).H a))
    (hE : ∀ (S T : Finset ι) (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) (y : P.M S),
      E T hT (P.res h y) = (RC.res F hQ (hWle S T h hS hT)).mapH a (E S hS y))
    (X : Cx.{1} R) (m : Cx.Hom X (RC F V₀ hQ) (RingHom.id R)) (hX : ∀ j, j ≠ a → Subsingleton (X.H j))
    (r : P.M ∅ ≃ₗ[R] X.H a)
    (hr : ∀ (S : Finset ι) (hS : S.Nonempty) (y : P.M ∅),
      (RC.res F hQ (hWV S hS)).mapH a (m.mapH a (r y)) = E S hS (P.res (Finset.empty_subset S) y)) (n : ℕ) :
    Function.Bijective (m.mapH n) := by sorry
