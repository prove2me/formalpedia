-- Prove2me | Theorems.hex_76.hex_95.Thm_GlobalTheory_Harm_exists_minorProd_eq_smul
-- name    : GlobalTheory.Harm.exists_minorProd_eq_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:48:59.539621+00:00
-- url     : https://prove2.me/theorems/76958f42-05dc-5be7-8648-53637f2ab5c7
-- title:
--   Harm: exists minor Prod eq smul
-- statement:
--   The Harm construction uses the exists minor Prod eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L199-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L199-L209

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

theorem GlobalTheory.Harm.exists_minorProd_eq_smul [Fintype T] (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    {ε ε' : T → Fin p → κ → R} {φ φ' : T → Fin q → κ → R}
    (hε : ∀ t a, ε t a ∈ Submodule.span R (ε' t '' Set.Iic a))
    (hφ : ∀ t b, φ t b ∈ Submodule.span R (φ' t '' Set.Iic b)) :
    ∃ r : R, minorProd c c' ε φ = r • minorProd c c' ε' φ' := by sorry
