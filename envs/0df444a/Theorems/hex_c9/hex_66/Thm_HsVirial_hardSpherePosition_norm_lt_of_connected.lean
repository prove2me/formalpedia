-- Prove2me | Theorems.hex_c9.hex_66.Thm_HsVirial_hardSpherePosition_norm_lt_of_connected
-- name    : HsVirial.hardSpherePosition_norm_lt_of_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:15.36929+00:00
-- url     : https://prove2.me/theorems/c96697f8-7220-5b18-a91e-82c973ab2cfd
-- title:
--   Hs Virial: hard Sphere Position norm lt of connected
-- statement:
--   The Hs Virial construction uses the hard Sphere Position norm lt of connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L215-L233
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L215-L233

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

theorem HsVirial.hardSpherePosition_norm_lt_of_connected {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d)
    (hG : (overlapGraph (hardSphereActiveExact r)).Connected)
    (i : Fin k) :
    ‖hardSpherePosition r i‖ < (k : ℝ) := by sorry
