-- Prove2me | Theorems.hex_65.hex_a8.Thm_GlobalTheory_Harm_exists_colAct_minorProd_eq
-- name    : GlobalTheory.Harm.exists_colAct_minorProd_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:01:31.964866+00:00
-- url     : https://prove2.me/theorems/65a8126d-3803-4927-ab82-b1c5c775bb64
-- title:
--   Harm: exists col Act minor Prod eq
-- statement:
--   The Harm construction uses the exists col Act minor Prod eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L230-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L230-L237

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

theorem GlobalTheory.Harm.exists_colAct_minorProd_eq [Fintype κ] [DecidableEq κ] (c : T → Fin p → ℕ)
    (c' : T → Fin q → ℕ) {ε ε' : T → Fin p → κ → K} {φ φ' : T → Fin q → κ → K}
    (hε : ∀ t, LinearIndependent K (ε t)) (hε' : ∀ t, LinearIndependent K (ε' t))
    (hφ : ∀ t, LinearIndependent K (φ t)) (hφ' : ∀ t, LinearIndependent K (φ' t))
    (h : IsPerp ε φ) (h' : IsPerp ε' φ') :
    ∃ g : T → GL κ K, colAct K T p q κ g (minorProd c c' ε φ) = minorProd c c' ε' φ' := by sorry
