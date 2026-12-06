-- Prove2me | Theorems.hex_c1.hex_a9.Thm_GlobalTheory_T_coeff_charpolyRev_mem_tracePowerProductRealSpan
-- name    : GlobalTheory.T.coeff_charpolyRev_mem_tracePowerProductRealSpan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:46:01.585821+00:00
-- url     : https://prove2.me/theorems/c1a917fd-c6e6-5497-a151-348cc592cd69
-- title:
--   T: coeff charpoly Rev mem trace Power Product Real Span
-- statement:
--   The T construction uses the coeff charpoly Rev mem trace Power Product Real Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffCharpolyRevMemTracePowerProductRealSpanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffCharpolyRevMemTracePowerProductRealSpanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_af.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffCharpolyRevMemTracePowerProductRealSpan
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_b2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffCharpolyRevMemTracePowerProductRealSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coeff_charpolyRev_mem_tracePowerProductRealSpan : ∀ {ι : Type} (m : ι → ℕ) (S : Type) [CommRing S] [Algebra ℝ S] (τ : ι) (k : ℕ), (fun A : Mat m S => (Matrix.charpolyRev (-(A τ))).coeff k) ∈ TrSpan m k S := by sorry
