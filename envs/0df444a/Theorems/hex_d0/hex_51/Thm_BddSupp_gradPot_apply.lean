-- Prove2me | Theorems.hex_d0.hex_51.Thm_BddSupp_gradPot_apply
-- name    : BddSupp.gradPot_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:41:20.050115+00:00
-- url     : https://prove2.me/theorems/d051e82c-f227-57a8-96d9-a14c5793a27f
-- title:
--   Bdd Supp: grad Pot apply
-- statement:
--   The Bdd Supp construction uses the grad Pot apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5912-L5916
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5912-L5916

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
variable {h : ℂ → ℝ}

theorem BddSupp.gradPot_apply {f : ℂ → ℝ} {M ρ : ℝ} (hf : BddSupp f M ρ) (w u : ℂ) :
    gradPot f w u = ∫ η, f η * gradKer (w - η) u := by sorry
