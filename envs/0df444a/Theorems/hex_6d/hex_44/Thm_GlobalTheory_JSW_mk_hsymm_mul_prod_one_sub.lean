-- Prove2me | Theorems.hex_6d.hex_44.Thm_GlobalTheory_JSW_mk_hsymm_mul_prod_one_sub
-- name    : GlobalTheory.JSW.mk_hsymm_mul_prod_one_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:26.804539+00:00
-- url     : https://prove2.me/theorems/6d44c08c-e055-5130-957a-4fcbc6bc0e14
-- title:
--   JSW: mk hsymm mul prod one sub
-- statement:
--   The JSW construction uses the mk hsymm mul prod one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MkSumProdHsymmMulProdOneSub.lean#L75-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MkSumProdHsymmMulProdOneSub.lean#L75-L88

import Mathlib
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_0c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MkSumProdHsymmMulProdOneSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open GlobalTheory GlobalTheory.JSW

theorem GlobalTheory.JSW.mk_hsymm_mul_prod_one_sub {n : ℕ} (α : Fin n → ℂ) (u : ℂ) :
    PowerSeries.mk (fun k => MvPolynomial.eval₂ (Int.castRingHom ℂ) α
        (MvPolynomial.hsymm (Fin n) ℤ k) * u ^ k) *
      ∏ i, (1 - PowerSeries.C (α i * u) * PowerSeries.X) = 1 := by sorry
