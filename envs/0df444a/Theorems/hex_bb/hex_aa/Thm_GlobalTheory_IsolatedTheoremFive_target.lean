-- Prove2me | Theorems.hex_bb.hex_aa.Thm_GlobalTheory_IsolatedTheoremFive_target
-- name    : GlobalTheory.IsolatedTheoremFive.target
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:02:40.272083+00:00
-- url     : https://prove2.me/theorems/bbaa8b30-fc66-4bc7-bbba-d6624ddcacfb
-- title:
--   Isolated Theorem Five: target
-- statement:
--   The Isolated Theorem Five construction uses the target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImportsExtra.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImportsExtra.lean#L21-L23

import Mathlib
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IsolatedTheoremFive

theorem GlobalTheory.IsolatedTheoremFive.target : ∀ {K K' : Type} [inst : Field K] [inst_1 : Field K'] (φ : K →+* K') {n d : ℕ} (E : Matrix (Fin n) (Fin d) K), Function.Injective (Matrix.mulVec E) → Function.Injective (Matrix.mulVec (Matrix.map E (⇑φ : K → K'))) := by sorry
