-- Prove2me | Theorems.hex_61.hex_f3.Thm_GlobalTheory_NondegenerateFinrank_finrank_eq_of_nondegenerate
-- name    : GlobalTheory.NondegenerateFinrank.finrank_eq_of_nondegenerate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:01:47.596366+00:00
-- url     : https://prove2.me/theorems/61f31f11-d865-4618-8c56-3e41272e391a
-- title:
--   Nondegenerate Finrank: finrank eq of nondegenerate
-- statement:
--   The Nondegenerate Finrank construction uses the finrank eq of nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankEqOfNondegenerate.lean#L5-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankEqOfNondegenerate.lean#L5-L25

import Mathlib
import Definitions.hex_c0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankEqOfNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NondegenerateFinrank

theorem GlobalTheory.NondegenerateFinrank.finrank_eq_of_nondegenerate {LL : Type} [Field LL] {V V' : Type} [AddCommGroup V] [Module LL V]
    [FiniteDimensional LL V] [AddCommGroup V'] [Module LL V'] [FiniteDimensional LL V']
    (P : V →ₗ[LL] V' →ₗ[LL] LL)
    (h1 : ∀ (x : V), (∀ (y : V'), P x y = 0) → x = 0)
    (h2 : ∀ (y : V'), (∀ (x : V), P x y = 0) → y = 0) :
    Module.finrank LL V = Module.finrank LL V' := by sorry
