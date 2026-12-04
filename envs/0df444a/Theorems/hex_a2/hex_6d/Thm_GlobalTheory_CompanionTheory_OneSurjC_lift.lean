-- Prove2me | Theorems.hex_a2.hex_6d.Thm_GlobalTheory_CompanionTheory_OneSurjC_lift
-- name    : GlobalTheory.CompanionTheory.OneSurjC.lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:34:59.915984+00:00
-- url     : https://prove2.me/theorems/a26d7d4b-0393-5cce-93b6-46448949b21e
-- title:
--   One Surj C: lift
-- statement:
--   The One Surj C construction uses the lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L148-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L148-L169

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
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
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R}

theorem GlobalTheory.CompanionTheory.OneSurjC.lift {a p : ℕ} (hex : ∀ s < a, ∀ p (y : K.X p s), K.dv p s y = 0 → y ∈ (K.col p).B s) (x₀ : K.X p a)
    (h1 : K.dv p a x₀ = 0) (h2 : K.dh p a x₀ ∈ (K.col (p + 1)).B a) :
    ∃ x, x ∈ K.T (p + a) ∧ K.D x = 0 ∧ Vn K (a + 1) x ∧ x p a = x₀ := by sorry
