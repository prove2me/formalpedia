-- Prove2me | Theorems.hex_ce.hex_91.Thm_GlobalTheory_Harm_exists_linearIndependent_perp_flag
-- name    : GlobalTheory.Harm.exists_linearIndependent_perp_flag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:02:26.627926+00:00
-- url     : https://prove2.me/theorems/ce91dfda-6172-457b-be7c-d48a674ac7bf
-- title:
--   Harm: exists linear Independent perp flag
-- statement:
--   The Harm construction uses the exists linear Independent perp flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L143-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L143-L160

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
variable {K : Type*} [Field K] {κ ι ι' : Type*} [Fintype κ]
variable [DecidableEq κ]
omit [DecidableEq κ]

theorem GlobalTheory.Harm.exists_linearIndependent_perp_flag {p q : ℕ} (hpq : p + q ≤ Fintype.card κ)
    (ε : Fin p → κ → K) (φ : Fin q → κ → K) (h : ∀ a b, ε a ⬝ᵥ φ b = 0) :
    ∃ (ε' : Fin p → κ → K) (φ' : Fin q → κ → K), LinearIndependent K ε' ∧
      LinearIndependent K φ' ∧ (∀ a b, ε' a ⬝ᵥ φ' b = 0) ∧
      (∀ a, ε a ∈ Submodule.span K (ε' '' Set.Iic a)) ∧
      ∀ b, φ b ∈ Submodule.span K (φ' '' Set.Iic b) := by sorry
