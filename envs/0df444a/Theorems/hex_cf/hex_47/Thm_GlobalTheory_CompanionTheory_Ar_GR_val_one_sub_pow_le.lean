-- Prove2me | Theorems.hex_cf.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_GR_val_one_sub_pow_le
-- name    : GlobalTheory.CompanionTheory.Ar.GR.val_one_sub_pow_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:56:25.483635+00:00
-- url     : https://prove2.me/theorems/cf47277c-c8d0-4636-bae1-8a34eec3c30f
-- title:
--   GR: val one sub pow le
-- statement:
--   The GR construction uses the val one sub pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GaussSumValuationTeichmuller.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GaussSumValuationTeichmuller.lean#L10-L15

import Mathlib
import Definitions.hex_0d.hex_e7.Def_ReciprocityTheory_DualLattices_SumInvMulTrace
import Definitions.hex_5b.hex_18.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardLe
import Definitions.hex_4f.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussSumValuationTeichmuller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR

theorem GlobalTheory.CompanionTheory.Ar.GR.val_one_sub_pow_le {K : Type} [Field K] (v : Valuation K NNReal) {x : K} (hx : v x = 1)
    (i : ℕ) : v (1 - x ^ i) ≤ v (1 - x) := by sorry
