-- Prove2me | Theorems.hex_c6.hex_e2.Thm_GlobalTheory_CompanionTheory_NatCoh_val_ch
-- name    : GlobalTheory.CompanionTheory.NatCoh.val_ch
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:07:45.84552+00:00
-- url     : https://prove2.me/theorems/c6e293b1-7d26-516a-9892-a9596257784c
-- title:
--   Nat Coh: val ch
-- statement:
--   The Nat Coh construction uses the val ch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L39-L40

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NatCoh

theorem GlobalTheory.CompanionTheory.NatCoh.val_ch {n : ℕ} (c : Fin (n + 1) → ℕ) (hc : Monotone c) {i j : Fin (n + 1)} (φ : i ⟶ j) :
    val ((ch c hc).map φ) = c j - c i := by sorry
