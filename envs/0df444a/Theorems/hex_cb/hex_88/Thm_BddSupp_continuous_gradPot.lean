-- Prove2me | Theorems.hex_cb.hex_88.Thm_BddSupp_continuous_gradPot
-- name    : BddSupp.continuous_gradPot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:40:38.661122+00:00
-- url     : https://prove2.me/theorems/cb88b060-2be5-5de6-a222-4d623d4289af
-- title:
--   Bdd Supp: continuous grad Pot
-- statement:
--   The Bdd Supp construction uses the continuous grad Pot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5436-L5439
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5436-L5439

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

theorem BddSupp.continuous_gradPot (hf : BddSupp f M ρ) : Continuous (gradPot f) := by sorry
