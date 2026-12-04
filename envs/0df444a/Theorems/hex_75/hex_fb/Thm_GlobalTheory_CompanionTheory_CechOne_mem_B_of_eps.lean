-- Prove2me | Theorems.hex_75.hex_fb.Thm_GlobalTheory_CompanionTheory_CechOne_mem_B_of_eps
-- name    : GlobalTheory.CompanionTheory.CechOne.mem_B_of_eps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:42:18.95823+00:00
-- url     : https://prove2.me/theorems/75fb7cbc-8b46-53a6-b2a9-8431458b6b42
-- title:
--   Cech One: mem B of eps
-- statement:
--   The Cech One construction uses the mem B of eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechDApply.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechDApply.lean#L79-L82

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_fe.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDApply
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
universe w w'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechOne
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R} {E : Cx.{w'} R} (e : DCx.AugRow E K) {a : ℕ}

theorem GlobalTheory.CompanionTheory.CechOne.mem_B_of_eps (hinj : ∀ q, Function.Injective (e.ε q)) (h : ∀ q, q ≤ a → LowB e q) {q : ℕ} (hq : q ≤ a)
    (z : E.X q) (hz : e.ε q z ∈ (K.col 0).B q) : z ∈ E.B q := by sorry
