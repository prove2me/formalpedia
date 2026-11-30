-- Prove2me | Theorems.hex_92.hex_cb.Thm_BddSupp_integrable_gradKer
-- name    : BddSupp.integrable_gradKer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:12:59.216373+00:00
-- url     : https://prove2.me/theorems/92cb136e-8b96-5c8d-a242-0d99cc390652
-- title:
--   Bdd Supp: integrable grad Ker
-- statement:
--   The Bdd Supp construction uses the integrable grad Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5326-L5333
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5326-L5333

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}

theorem BddSupp.integrable_gradKer (hf : BddSupp f M ρ) (w : ℂ) :
    Integrable (fun η => f η • gradKer (w - η)) := by sorry
