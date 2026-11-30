-- Prove2me | Theorems.hex_4a.hex_03.Thm_GlobalTheory_TaylorSubst_subst_decomp
-- name    : GlobalTheory.TaylorSubst.subst_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:37:07.819682+00:00
-- url     : https://prove2.me/theorems/4a03d688-f22c-4ae2-a2c4-5accca92a360
-- title:
--   Taylor Subst: subst decomp
-- statement:
--   The Taylor Subst construction uses the subst decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesTaylorSubstFirstOrder.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesTaylorSubstFirstOrder.lean#L11-L19

import Mathlib
import Definitions.hex_c8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesTaylorSubstFirstOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.TaylorSubst
variable {k : Type} [Field k]

theorem GlobalTheory.TaylorSubst.subst_decomp (χ u : PowerSeries k) (hu : PowerSeries.constantCoeff u = 0) :
    (χ.subst u : PowerSeries k) =
      u * ((PowerSeries.mk fun p => PowerSeries.coeff (p + 1) χ).subst u : PowerSeries k)
        + PowerSeries.C (PowerSeries.constantCoeff χ) := by sorry
