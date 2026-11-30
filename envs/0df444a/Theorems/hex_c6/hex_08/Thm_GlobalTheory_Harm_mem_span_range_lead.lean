-- Prove2me | Theorems.hex_c6.hex_08.Thm_GlobalTheory_Harm_mem_span_range_lead
-- name    : GlobalTheory.Harm.mem_span_range_lead
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:49:55.02245+00:00
-- url     : https://prove2.me/theorems/c6087522-d1fb-4071-be10-18f6d34ede42
-- title:
--   Harm: mem span range lead
-- statement:
--   The Harm construction uses the mem span range lead property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L180-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L180-L185

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T κ : Type*} {p q : ℕ} [Fintype κ]

theorem GlobalTheory.Harm.mem_span_range_lead {M : Type*} [AddCommGroup M] [Module R M] {m : ℕ} {v w : Fin m → M}
    (h : ∀ b, v b ∈ Submodule.span R (w '' Set.Iic b)) (i : Fin m) (b : Fin (i.val + 1)) :
    v (lead i b) ∈ Submodule.span R (Set.range fun a => w (lead i a)) := by sorry
