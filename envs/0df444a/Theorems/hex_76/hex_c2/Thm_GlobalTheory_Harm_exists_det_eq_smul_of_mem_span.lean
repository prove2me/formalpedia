-- Prove2me | Theorems.hex_76.hex_c2.Thm_GlobalTheory_Harm_exists_det_eq_smul_of_mem_span
-- name    : GlobalTheory.Harm.exists_det_eq_smul_of_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:49:27.504669+00:00
-- url     : https://prove2.me/theorems/76c28880-cb10-44b3-bd34-3ebc7b013141
-- title:
--   Harm: exists det eq smul of mem span
-- statement:
--   The Harm construction uses the exists det eq smul of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L168-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L168-L178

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

theorem GlobalTheory.Harm.exists_det_eq_smul_of_mem_span {A M ι : Type*} [CommRing A] [Algebra R A] [AddCommGroup M]
    [Module R M] [Fintype ι] [DecidableEq ι] (L : ι → M →ₗ[R] A) (v w : ι → M)
    (h : ∀ b, v b ∈ Submodule.span R (Set.range w)) :
    ∃ r : R, (Matrix.of fun a b => L a (v b)).det = r • (Matrix.of fun a b => L a (w b)).det := by sorry
