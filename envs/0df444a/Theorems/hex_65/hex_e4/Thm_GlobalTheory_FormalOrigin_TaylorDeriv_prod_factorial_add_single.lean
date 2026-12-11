-- Prove2me | Theorems.hex_65.hex_e4.Thm_GlobalTheory_FormalOrigin_TaylorDeriv_prod_factorial_add_single
-- name    : GlobalTheory.FormalOrigin.TaylorDeriv.prod_factorial_add_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T16:55:22.667144+00:00
-- url     : https://prove2.me/theorems/65e4d0f4-3e78-5c5f-84d2-a356a5c6b622
-- title:
--   Taylor Deriv: prod factorial add single
-- statement:
--   The Taylor Deriv construction uses the prod factorial add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesDerivationEqPderiv.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesDerivationEqPderiv.lean#L54-L65

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesDerivationEqPderiv
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin
open GlobalTheory GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.TaylorDeriv

theorem GlobalTheory.FormalOrigin.TaylorDeriv.prod_factorial_add_single {n : ℕ} (α : Fin n →₀ ℕ) (a : Fin n) :
    ∏ i, (((α + Finsupp.single a 1 : Fin n →₀ ℕ) i).factorial : ℚ)
      = (∏ i, ((α i).factorial : ℚ)) * ((α a : ℚ) + 1) := by sorry
