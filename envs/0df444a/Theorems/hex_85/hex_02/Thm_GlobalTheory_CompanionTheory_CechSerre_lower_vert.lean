-- Prove2me | Theorems.hex_85.hex_02.Thm_GlobalTheory_CompanionTheory_CechSerre_lower_vert
-- name    : GlobalTheory.CompanionTheory.CechSerre.lower_vert
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:46:17.527366+00:00
-- url     : https://prove2.me/theorems/8502e5dd-7e11-5a33-8aed-3cefeb22a550
-- title:
--   Cech Serre: lower vert
-- statement:
--   The Cech Serre construction uses the lower vert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfCechSpectralSequence.lean#L359-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfCechSpectralSequence.lean#L359-L378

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

theorem GlobalTheory.CompanionTheory.CechSerre.lower_vert (x : ∀ p q, K.X p q) (hT : x ∈ K.T n) {a q : ℕ} (haq : a + q = n) (h0 : ∀ p q, p < a → x p q = 0)
    (v₁ : K.X a q) (W₁ : ∀ p q, K.X p q) (hs : ∀ p q, p + q + 1 ≠ n → W₁ p q = 0) (hW₁ : K.D W₁ = K.sgl a q v₁)
    (hv : x a q - v₁ ∈ (K.col a).B q) :
    ∃ W : ∀ p q, K.X p q, (∀ p q, p + q + 1 ≠ n → W p q = 0) ∧ ∀ p r, p < a + 1 → (x - K.D W) p r = 0 := by sorry
