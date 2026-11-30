-- Prove2me | Theorems.hex_68.hex_62.Thm_BddSupp_integrable
-- name    : BddSupp.integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:38:19.469408+00:00
-- url     : https://prove2.me/theorems/68624948-4fe8-5c57-ac3b-ffc2cfd5efef
-- title:
--   Bdd Supp: integrable
-- statement:
--   The Bdd Supp construction uses the integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5081-L5089
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5081-L5089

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

theorem BddSupp.integrable (hf : BddSupp f M ρ) : Integrable f := by sorry
