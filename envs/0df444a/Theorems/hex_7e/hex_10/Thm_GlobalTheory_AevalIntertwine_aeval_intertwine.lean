-- Prove2me | Theorems.hex_7e.hex_10.Thm_GlobalTheory_AevalIntertwine_aeval_intertwine
-- name    : GlobalTheory.AevalIntertwine.aeval_intertwine
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:38:18.042374+00:00
-- url     : https://prove2.me/theorems/7e103375-8909-43e3-81d0-efd116d2e6a3
-- title:
--   Aeval Intertwine: aeval intertwine
-- statement:
--   The Aeval Intertwine construction uses the aeval intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalIntertwine.lean#L5-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalIntertwine.lean#L5-L18

import Mathlib
import Definitions.hex_0f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalIntertwine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AevalIntertwine

theorem GlobalTheory.AevalIntertwine.aeval_intertwine : ∀ {K M N : Type} [inst : Field K] [inst_1 : AddCommGroup M] [inst_2 : Module K M] [inst_3 : AddCommGroup N] [inst_4 : Module K N] (f : M →ₗ[K] N) (A : Module.End K M) (B : Module.End K N), (∀ (x : M), (f : M → N) ((A : M → M) x) = (B : N → N) ((f : M → N) x)) → ∀ (p : Polynomial K) (x : M), (f : M → N) (((Polynomial.aeval A : Polynomial K → Module.End K M) p : M → M) x) = ((Polynomial.aeval B : Polynomial K → Module.End K N) p : N → N) ((f : M → N) x) := by sorry
