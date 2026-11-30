-- Prove2me | Theorems.hex_9b.hex_1c.Thm_HsVirial_measurable_finite_bool_comp
-- name    : HsVirial.measurable_finite_bool_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:24:03.426833+00:00
-- url     : https://prove2.me/theorems/9b1c5e23-a2ba-5049-8d7b-62a082a9b6d6
-- title:
--   Hs Virial: measurable finite bool comp
-- statement:
--   The Hs Virial construction uses the measurable finite bool comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L124-L131
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L124-L131

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.measurable_finite_bool_comp {X E Y : Type*}
    [MeasurableSpace X] [Fintype E] [DecidableEq E]
    [MeasurableSpace Y]
    (active : X → E → Bool)
    (hactive : ∀ e, Measurable (fun x => active x e))
    (g : (E → Bool) → Y) :
    Measurable (fun x => g (active x)) := by sorry
