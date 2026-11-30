-- Prove2me | Theorems.hex_4f.hex_7b.Thm_GlobalTheory_SepCentralizer_exists_eq_aeval_of_commute
-- name    : GlobalTheory.SepCentralizer.exists_eq_aeval_of_commute
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:09.148195+00:00
-- url     : https://prove2.me/theorems/4f7badd3-1b8d-5e0e-823d-1c45cd2c6ddd
-- title:
--   Sep Centralizer: exists eq aeval of commute
-- statement:
--   The Sep Centralizer construction uses the exists eq aeval of commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqAevalOfCommuteOfSeparable.lean#L129-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqAevalOfCommuteOfSeparable.lean#L129-L139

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

theorem GlobalTheory.SepCentralizer.exists_eq_aeval_of_commute {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (g c : Module.End K V) (hs : g.charpoly.Separable)
    (hc : c * g = g * c) : ∃ p : K[X], c = aeval g p := by sorry
