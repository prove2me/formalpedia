-- Prove2me | Theorems.hex_a0.hex_49.Thm_GlobalTheory_SepCentralizer_exists_cyclic
-- name    : GlobalTheory.SepCentralizer.exists_cyclic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:15.392906+00:00
-- url     : https://prove2.me/theorems/a049c317-0c41-5729-b636-28399448498d
-- title:
--   Sep Centralizer: exists cyclic
-- statement:
--   The Sep Centralizer construction uses the exists cyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqAevalOfCommuteOfSeparable.lean#L104-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqAevalOfCommuteOfSeparable.lean#L104-L127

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

theorem GlobalTheory.SepCentralizer.exists_cyclic {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (g : Module.End K V) (hs : g.charpoly.Separable) :
    ∃ e : V, ∀ v : V, ∃ q : K[X], aeval g q e = v := by sorry
