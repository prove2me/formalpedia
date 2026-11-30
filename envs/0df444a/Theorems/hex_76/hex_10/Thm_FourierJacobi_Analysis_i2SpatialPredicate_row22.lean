-- Prove2me | Theorems.hex_76.hex_10.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row22
-- name    : FourierJacobi.Analysis.i2SpatialPredicate_row22
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:46:04.576125+00:00
-- url     : https://prove2.me/theorems/76103ba2-661d-5040-ae35-a1aa071b9a7a
-- title:
--   Analysis: i2 Spatial Predicate row22
-- statement:
--   The Analysis construction uses the i2 Spatial Predicate row22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Predicates.lean#L49-L49
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Predicates.lean#L49-L49

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis

theorem FourierJacobi.Analysis.i2SpatialPredicate_row22 (p : ℤ × ℤ × ℤ) : i2SpatialPredicate 22 p ↔ (p.1 ≤ 0 ∧ p.2.1 < -1 ∧ p.2.1 ≤ p.2.2 ∧ 2*p.2.2 = p.2.1-2) := by sorry
