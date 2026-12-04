-- Prove2me | Theorems.hex_61.hex_f8.Thm_GlobalTheory_CompanionTheory_ChartBijOf_one_bij
-- name    : GlobalTheory.CompanionTheory.ChartBijOf.one_bij
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:18:53.061182+00:00
-- url     : https://prove2.me/theorems/61f8fd1c-2b0e-58e3-9525-7b46ccd0323f
-- title:
--   Chart Bij Of: one bij
-- statement:
--   The Chart Bij Of construction uses the one bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIsLocalizationAway.lean#L17-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIsLocalizationAway.lean#L17-L76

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

theorem GlobalTheory.CompanionTheory.ChartBijOf.one_bij (hL : OneLow) (hR : OneRes) {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] (A : Sy.{1} R ι) (a : ℕ)
    (hD : A.Desc) (hO : A.One a) (P : PM.{0} R ι) (hP : P.Ex)
    (E : ∀ S : Finset ι, S.Nonempty → (P.M S ≃ₗ[R] (A.K S).H a))
    (hE : ∀ (S T : Finset ι) (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) (y : P.M S),
      E T hT (P.res h y) = (A.res h).mapH a (E S hS y))
    (X : Cx.{1} R) (f : Cx.Hom X (A.K ∅) (RingHom.id R)) (hX : ∀ j, j ≠ a → Subsingleton (X.H j))
    (r : P.M ∅ ≃ₗ[R] X.H a)
    (hr : ∀ (S : Finset ι) (hS : S.Nonempty) (y : P.M ∅),
      (A.res (Finset.empty_subset S)).mapH a (f.mapH a (r y)) = E S hS (P.res (Finset.empty_subset S) y)) (n : ℕ) :
    Function.Bijective (f.mapH n) := by sorry
