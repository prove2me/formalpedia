-- Prove2me | Theorems.hex_9f.hex_a1.Thm_BddSupp_integrable_gradReg
-- name    : BddSupp.integrable_gradReg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:40:27.569791+00:00
-- url     : https://prove2.me/theorems/9fa15dcc-95b6-5a19-80e6-6411b6aad04d
-- title:
--   Bdd Supp: integrable grad Reg
-- statement:
--   The Bdd Supp construction uses the integrable grad Reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5335-L5342
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5335-L5342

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

theorem BddSupp.integrable_gradReg (hf : BddSupp f M ρ) {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    Integrable (fun η => f η • gradReg ε (w - η)) := by sorry
