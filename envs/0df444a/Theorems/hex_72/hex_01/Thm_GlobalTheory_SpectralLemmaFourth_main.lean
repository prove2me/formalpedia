-- Prove2me | Theorems.hex_72.hex_01.Thm_GlobalTheory_SpectralLemmaFourth_main
-- name    : GlobalTheory.SpectralLemmaFourth.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:13:18.603274+00:00
-- url     : https://prove2.me/theorems/7201992d-6927-49c6-837a-9fea7e55cc79
-- title:
--   Spectral Lemma Fourth: main
-- statement:
--   The Spectral Lemma Fourth construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsFurtherSide.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsFurtherSide.lean#L5-L8

import Mathlib
import Definitions.hex_5b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherSide
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SpectralLemmaFourth

theorem GlobalTheory.SpectralLemmaFourth.main : (let d1 : {n : Type} → [Fintype n] → Matrix n n ℂ → (n → ℂ) → (n → ℂ) → ℂ := @(fun {n : Type} [Fintype n] (M : Matrix n n ℂ) (u v : n → ℂ) ↦ u ⬝ᵥ Matrix.mulVec M (Star.star v)); ∀ {n : Type} [inst : Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (u v v' : n → ℂ), d1 M u (v - v') = d1 M u v - d1 M u v') := by sorry
