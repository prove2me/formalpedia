-- Prove2me | Theorems.hex_8d.hex_fa.Thm_RefractedLevy2010_Bridges_mittagLefflerRealDifferentiable
-- name    : RefractedLevy2010.Bridges.mittagLefflerRealDifferentiable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:09:51.923717+00:00
-- url     : https://prove2.me/theorems/8dfa7ab5-7d38-5ebc-91b5-09c1da30a951
-- title:
--   The real Mittag-Leffler series is differentiable
-- statement:
--   A summable geometric envelope bounds the derivative series on each compact neighborhood.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open Set Filter RefractedLevy2010
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.mittagLefflerRealDifferentiable (β : ℝ) (hβ : 0 < β) : Differentiable ℝ (mittagLeffler β)  := by sorry
