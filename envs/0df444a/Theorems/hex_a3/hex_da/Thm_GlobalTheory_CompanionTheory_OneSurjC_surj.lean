-- Prove2me | Theorems.hex_a3.hex_da.Thm_GlobalTheory_CompanionTheory_OneSurjC_surj
-- name    : GlobalTheory.CompanionTheory.OneSurjC.surj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:34:57.216631+00:00
-- url     : https://prove2.me/theorems/a3da261a-28b3-56ba-8c9c-1777666db5f7
-- title:
--   One Surj C: surj
-- statement:
--   The One Surj C construction uses the surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L198-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L198-L249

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

theorem GlobalTheory.CompanionTheory.OneSurjC.surj {L : DCx.{w'} R} (φ : DCx.Hom K L (RingHom.id R)) (a : ℕ)
    (hK : ∀ s, s ≠ a → ∀ p (y : K.X p s), K.dv p s y = 0 → y ∈ (K.col p).B s)
    (hL : ∀ s, s ≠ a → ∀ p (y : L.X p s), L.dv p s y = 0 → y ∈ (L.col p).B s)
    (S : ∀ p (y : L.X p a), L.dv p a y = 0 → L.dh p a y ∈ (L.col (p + 1)).B a →
      ∃ x : K.X p a, K.dv p a x = 0 ∧ K.dh p a x ∈ (K.col (p + 1)).B a ∧ φ.f p a x - y ∈ (L.col p).B a)
    (n : ℕ) : Function.Surjective (φ.tot.mapH n) := by sorry
