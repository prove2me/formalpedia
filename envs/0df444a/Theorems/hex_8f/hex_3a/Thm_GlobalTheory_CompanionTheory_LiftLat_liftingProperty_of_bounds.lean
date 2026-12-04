-- Prove2me | Theorems.hex_8f.hex_3a.Thm_GlobalTheory_CompanionTheory_LiftLat_liftingProperty_of_bounds
-- name    : GlobalTheory.CompanionTheory.LiftLat.liftingProperty_of_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:07:54.808441+00:00
-- url     : https://prove2.me/theorems/8f3a5b9a-6320-5200-b653-4939d18f392f
-- title:
--   Lift Lat: lifting Property of bounds
-- statement:
--   The Lift Lat construction uses the lifting Property of bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LiftPOfBounds.lean#L265-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LiftPOfBounds.lean#L265-L305

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7b.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsionStatement
import Definitions.hex_25.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseLimitCohomologyComparisonStatement
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_9d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftPOfBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftLat
variable {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L))

theorem GlobalTheory.CompanionTheory.LiftLat.liftingProperty_of_bounds (c : b.R) (s : ℕ) (hzero : ∀ T : Q.FullSubcategory, (sFil Q (s : ℤ)).S T = ⊥)
    (htf : ∀ (r : ℤ) (T : Q.FullSubcategory) (x : (sP Q).A.obj T), c • x ∈ (sFil Q r).S T → x ∈ (sFil Q r).S T)
    (hQ : ∀ t : ℕ, t ≤ s → ∀ j, AFG c (HQ Q 0 t j))
    (hb : ∀ (M M' : Type 1) [AddCommGroup M] [Module b.R M] [AddCommGroup M'] [Module b.R M'], AFG c M → AFG c M' →
      ∃ k : ℕ, (∀ (x : M') (n : ℕ), c ^ n • x = 0 → c ^ k • x = 0) ∧
      (∀ x : M, (∀ n : ℕ, ∃ y, x = c ^ n • y) → c ^ k • x = 0) ∧
      ∀ x : ℕ → M, (∀ n, ∃ y, x (n + 1) - x n = c ^ n • y) → ∃ z : M, ∀ n, ∃ y, z - c ^ k • x n = c ^ n • y) (j : ℕ) :
    ∃ e : ℕ, LiftP Q c s j e := by sorry
