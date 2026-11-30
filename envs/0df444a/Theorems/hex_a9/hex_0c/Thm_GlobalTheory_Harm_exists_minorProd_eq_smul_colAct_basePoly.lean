-- Prove2me | Theorems.hex_a9.hex_0c.Thm_GlobalTheory_Harm_exists_minorProd_eq_smul_colAct_basePoly
-- name    : GlobalTheory.Harm.exists_minorProd_eq_smul_colAct_basePoly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:01:52.162333+00:00
-- url     : https://prove2.me/theorems/a90c8df3-e35a-4e09-9d5a-7d69d21dd376
-- title:
--   Harm: exists minor Prod eq smul col Act base Poly
-- statement:
--   The Harm construction uses the exists minor Prod eq smul col Act base Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L259-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L259-L265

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
variable (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)

theorem GlobalTheory.Harm.exists_minorProd_eq_smul_colAct_basePoly {ε : T → Fin p → Fin n → K}
    {φ : T → Fin q → Fin n → K} (hp : IsPerp ε φ) :
    ∃ (r : K) (g : T → GL (Fin n) K),
      minorProd c c' ε φ = r • colAct K T p q (Fin n) g (basePoly K h c c') := by sorry
