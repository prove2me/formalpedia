-- Prove2me | Theorems.hex_a2.hex_d8.Thm_GlobalTheory_CompanionTheory_NatCoh_ch_congr
-- name    : GlobalTheory.CompanionTheory.NatCoh.ch_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:07:43.563452+00:00
-- url     : https://prove2.me/theorems/a2d86d55-86f3-5366-97ca-3e82d44143fa
-- title:
--   Nat Coh: ch congr
-- statement:
--   The Nat Coh construction uses the ch congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L47-L48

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

theorem GlobalTheory.CompanionTheory.NatCoh.ch_congr {n : ℕ} {c c' : Fin (n + 1) → ℕ} (hc : Monotone c) (hc' : Monotone c') (h : c = c') : ch c hc = ch c' hc' := by sorry
