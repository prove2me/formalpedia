-- Prove2me | Theorems.hex_d7.hex_41.Thm_GlobalTheory_SepCentralizer_exists_ne_zero_aeval_eq_zero
-- name    : GlobalTheory.SepCentralizer.exists_ne_zero_aeval_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:14.75254+00:00
-- url     : https://prove2.me/theorems/d7410199-af69-5f9c-9abb-fa432c5ad311
-- title:
--   Sep Centralizer: exists ne zero aeval eq zero
-- statement:
--   The Sep Centralizer construction uses the exists ne zero aeval eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqAevalOfCommuteOfSeparable.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqAevalOfCommuteOfSeparable.lean#L8-L38

import Mathlib
import Definitions.hex_83.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqAevalOfCommuteOfSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.SepCentralizer

theorem GlobalTheory.SepCentralizer.exists_ne_zero_aeval_eq_zero {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (g : Module.End K V) (p : K[X]) (hp : Irreducible p)
    (hdvd : p ∣ g.charpoly) : ∃ w : V, w ≠ 0 ∧ aeval g p w = 0 := by sorry
