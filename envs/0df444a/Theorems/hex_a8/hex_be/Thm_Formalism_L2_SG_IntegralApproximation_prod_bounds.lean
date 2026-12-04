-- Prove2me | Theorems.hex_a8.hex_be.Thm_Formalism_L2_SG_IntegralApproximation_prod_bounds
-- name    : Formalism.L2.SG.IntegralApproximation.prod_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:55:27.046152+00:00
-- url     : https://prove2.me/theorems/a8be743a-f498-546d-862b-98a72634b691
-- title:
--   Integral Approximation: prod bounds
-- statement:
--   The Integral Approximation construction uses the prod bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntegralApproximation.lean#L171-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntegralApproximation.lean#L171-L226

import Mathlib
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_e6.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntegralApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.IntegralApproximation

theorem Formalism.L2.SG.IntegralApproximation.prod_bounds (N : ℕ) (hN : 2 ≤ N) (η : ℝ) (hη : η = 1 ∨ η = -1) (a b k : ℕ) (hk : 1 ≤ k)
    (hak : k ≤ a) :
    Real.exp (-(4 * ((N : ℝ)⁻¹) ^ k)) ≤ ∏ i ∈ Finset.Icc a b, (1 - η ^ i / (N : ℝ) ^ i) ∧
      ∏ i ∈ Finset.Icc a b, (1 - η ^ i / (N : ℝ) ^ i) ≤ Real.exp (4 * ((N : ℝ)⁻¹) ^ k) := by sorry
