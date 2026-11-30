-- Prove2me | Theorems.hex_ce.hex_c7.Thm_GlobalTheory_PsCo_Pc1_iteratedDeriv_scale_eq_zero
-- name    : GlobalTheory.PsCo.Pc1.iteratedDeriv_scale_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:15:24.593467+00:00
-- url     : https://prove2.me/theorems/cec7ef81-dad5-539a-bdd8-0614449d5c0e
-- title:
--   Pc1: iterated Deriv scale eq zero
-- statement:
--   The Pc1 construction uses the iterated Deriv scale eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCutFnIteratedDerivScale.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCutFnIteratedDerivScale.lean#L11-L18

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_b0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCutFnIteratedDerivScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc1

theorem GlobalTheory.PsCo.Pc1.iteratedDeriv_scale_eq_zero {G : ℝ → ℝ} (hG : ∀ x, 1 ≤ x → G x = 0) {t : ℝ} (ht : 0 < t) (k : ℕ)
    {x : ℝ} (hx : 1 < t * x) : iteratedDeriv k (fun y => G (t * y)) x = 0 := by sorry
