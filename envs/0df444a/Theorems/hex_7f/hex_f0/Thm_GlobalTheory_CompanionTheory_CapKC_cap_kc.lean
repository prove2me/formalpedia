-- Prove2me | Theorems.hex_7f.hex_f0.Thm_GlobalTheory_CompanionTheory_CapKC_cap_kc
-- name    : GlobalTheory.CompanionTheory.CapKC.cap_kc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:28.685945+00:00
-- url     : https://prove2.me/theorems/7ff0087b-3cb6-5382-8b6b-5230fbe8fd46
-- title:
--   Cap KC: cap kc
-- statement:
--   The Cap KC construction uses the cap kc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoverIntersectionGradedIso.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoverIntersectionGradedIso.lean#L49-L53

import Mathlib
import Definitions.hex_68.hex_43.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_FormCos
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_33.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverIntersectionGradedIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Glob
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapKC
variable {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
variable (U : Cov q) (a n : ℕ) (i : Fin (n + 1) → U.ι)

theorem GlobalTheory.CompanionTheory.CapKC.cap_kc : ∀ {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (U : Cov q) (a n : ℕ)
    (i : Fin (n + 1) → U.ι) (r : ℕ), Nonempty (HU (Fk q U a) (capT (Vk q U a) i) r ≃+ HQ (KS q (a + 1) {capO U.U i}) (a : ℤ) ((a : ℤ) + 1) r) := by sorry
