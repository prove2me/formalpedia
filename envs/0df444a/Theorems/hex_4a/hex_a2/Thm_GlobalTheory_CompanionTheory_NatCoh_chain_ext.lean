-- Prove2me | Theorems.hex_4a.hex_a2.Thm_GlobalTheory_CompanionTheory_NatCoh_chain_ext
-- name    : GlobalTheory.CompanionTheory.NatCoh.chain_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:09:23.929135+00:00
-- url     : https://prove2.me/theorems/4aa22bde-b1f5-4c95-b0ac-5d013c8f154d
-- title:
--   Nat Coh: chain ext
-- statement:
--   The Nat Coh construction uses the chain ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L42-L45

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

theorem GlobalTheory.CompanionTheory.NatCoh.chain_ext {n : ℕ} {s t : Ch n} (h : ∀ (i j : Fin (n + 1)) (φ : i ⟶ j), val (s.map φ) = val (t.map φ)) : s = t := by sorry
