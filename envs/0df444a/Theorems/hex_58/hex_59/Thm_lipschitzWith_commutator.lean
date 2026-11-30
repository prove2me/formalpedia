-- Prove2me | Theorems.hex_58.hex_59.Thm_lipschitzWith_commutator
-- name    : lipschitzWith_commutator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:59:29.837839+00:00
-- url     : https://prove2.me/theorems/58591890-b626-5751-83a1-6ece1392cf88
-- title:
--   lipschitz With commutator: lipschitz With commutator
-- statement:
--   The lipschitz With commutator construction uses the lipschitz With commutator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L675-L686
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L675-L686

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable [CompleteSpace 𝔸]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem lipschitzWith_commutator {M : ℝ} {c : E →L[ℂ] E} (hc : ‖c‖ ≤ M) :
    LipschitzWith (2 * M).toNNReal (fun x : E →L[ℂ] E => c * x - x * c) := by sorry
