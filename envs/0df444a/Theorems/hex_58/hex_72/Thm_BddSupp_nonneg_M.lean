-- Prove2me | Theorems.hex_58.hex_72.Thm_BddSupp_nonneg_M
-- name    : BddSupp.nonneg_M
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:05:01.742224+00:00
-- url     : https://prove2.me/theorems/5872f784-58ca-5cf0-ae7e-f454ef245cdf
-- title:
--   Bdd Supp: nonneg M
-- statement:
--   The Bdd Supp construction uses the nonneg M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5112-L5112
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5112-L5112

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

theorem BddSupp.nonneg_M (hf : BddSupp f M ρ) : 0 ≤ M := by sorry
