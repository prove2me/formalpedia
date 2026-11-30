-- Prove2me | Theorems.hex_6b.hex_40.Thm_GlobalTheory_Harm_exists_linearEquiv_comp_eq_and_apply_eq
-- name    : GlobalTheory.Harm.exists_linearEquiv_comp_eq_and_apply_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:02:05.060824+00:00
-- url     : https://prove2.me/theorems/6b402f64-ca45-46d4-9049-5d45dd265415
-- title:
--   Harm: exists linear Equiv comp eq and apply eq
-- statement:
--   The Harm construction uses the exists linear Equiv comp eq and apply eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L25-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L25-L59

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
variable {K V V' W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V'] [AddCommGroup W] [Module K W]

theorem GlobalTheory.Harm.exists_linearEquiv_comp_eq_and_apply_eq [FiniteDimensional K V] {E E' : V →ₗ[K] W}
    (hE : Function.Surjective E) (hE' : Function.Surjective E') {v v' : ι → V}
    (hv : LinearIndependent K v) (hv' : LinearIndependent K v') (h : ∀ i, E (v i) = 0)
    (h' : ∀ i, E' (v' i) = 0) :
    ∃ g : V ≃ₗ[K] V, (∀ x, E' (g x) = E x) ∧ ∀ i, g (v i) = v' i := by sorry
