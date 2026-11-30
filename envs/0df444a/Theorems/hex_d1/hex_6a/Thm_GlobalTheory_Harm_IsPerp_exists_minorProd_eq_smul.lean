-- Prove2me | Theorems.hex_d1.hex_6a.Thm_GlobalTheory_Harm_IsPerp_exists_minorProd_eq_smul
-- name    : GlobalTheory.Harm.IsPerp.exists_minorProd_eq_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:12:46.175803+00:00
-- url     : https://prove2.me/theorems/d16a4f5b-fe3a-498c-8feb-df4837208ad1
-- title:
--   Is Perp: exists minor Prod eq smul
-- statement:
--   The Is Perp construction uses the exists minor Prod eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L239-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L239-L248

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
variable {K : Type*} [Field K] {T κ : Type*} [Fintype T] {p q n : ℕ}

theorem GlobalTheory.Harm.IsPerp.exists_minorProd_eq_smul [Fintype κ] (hpq : p + q ≤ Fintype.card κ)
    (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ) {ε : T → Fin p → κ → K} {φ : T → Fin q → κ → K}
    (h : IsPerp ε φ) :
    ∃ (r : K) (ε' : T → Fin p → κ → K) (φ' : T → Fin q → κ → K),
      (∀ t, LinearIndependent K (ε' t)) ∧ (∀ t, LinearIndependent K (φ' t)) ∧ IsPerp ε' φ' ∧
      minorProd c c' ε φ = r • minorProd c c' ε' φ' := by sorry
