-- Prove2me | Theorems.hex_c2.hex_5c.Thm_GlobalTheory_CompanionTheory_NatCoh_face_ch
-- name    : GlobalTheory.CompanionTheory.NatCoh.face_ch
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:07:43.246551+00:00
-- url     : https://prove2.me/theorems/c25c6942-da59-5b78-8c39-af0135d84e0f
-- title:
--   Nat Coh: face ch
-- statement:
--   The Nat Coh construction uses the face ch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L70-L71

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

theorem GlobalTheory.CompanionTheory.NatCoh.face_ch {n : ℕ} (j : Fin (n + 2)) (c : Fin (n + 2) → ℕ) (hc : Monotone c) :
    face j (ch c hc) = ch (c ∘ j.succAbove) (hc.comp (Fin.strictMono_succAbove j).monotone) := by sorry
