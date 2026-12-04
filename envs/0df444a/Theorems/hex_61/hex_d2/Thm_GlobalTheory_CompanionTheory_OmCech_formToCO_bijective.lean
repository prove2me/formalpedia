-- Prove2me | Theorems.hex_61.hex_d2.Thm_GlobalTheory_CompanionTheory_OmCech_formToCO_bijective
-- name    : GlobalTheory.CompanionTheory.OmCech.formToCO_bijective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:44:51.745988+00:00
-- url     : https://prove2.me/theorems/61d2088b-2f4e-523d-a258-ad79eda12f2b
-- title:
--   Om Cech: form To CO bijective
-- statement:
--   The Om Cech construction uses the form To CO bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormsToCechBijective.lean#L32-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormsToCechBijective.lean#L32-L60

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_8c.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OmCech

theorem GlobalTheory.CompanionTheory.OmCech.formToCO_bijective : ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) {ι : Type}
    (U : ι → X.Opens) (hUaff : ∀ (n : ℕ) (i : Fin (n + 1) → ι), IsAffineOpen (⨅ a, U (i a))) (a j : ℕ),
    Function.Bijective (formToCO q U a j) := by sorry
