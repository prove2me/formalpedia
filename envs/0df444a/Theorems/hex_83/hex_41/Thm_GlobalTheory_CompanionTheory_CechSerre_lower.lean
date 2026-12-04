-- Prove2me | Theorems.hex_83.hex_41.Thm_GlobalTheory_CompanionTheory_CechSerre_lower
-- name    : GlobalTheory.CompanionTheory.CechSerre.lower
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:46:13.747018+00:00
-- url     : https://prove2.me/theorems/83418275-9cb8-57ed-a2f8-c85913c21e69
-- title:
--   Cech Serre: lower
-- statement:
--   The Cech Serre construction uses the lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfCechSpectralSequence.lean#L324-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfCechSpectralSequence.lean#L324-L344

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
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
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R] (K : DCx.{w} R) {n : ℕ}

theorem GlobalTheory.CompanionTheory.CechSerre.lower {a : ℕ} (z : Zf K n a) (W : ∀ p q, K.X p q) (hs : ∀ p q, p + q + 1 ≠ n → W p q = 0)
    (hW : ∀ p r, p < a + 1 → (z.1.1.1 - K.D W) p r = 0) : clsZ K n a z ∈ Ff K n (a + 1) := by sorry
