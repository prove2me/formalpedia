-- Prove2me | Theorems.hex_75.hex_4f.Thm_FourierJacobi_Analysis_geometricRange_undamped
-- name    : FourierJacobi.Analysis.geometricRange_undamped
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:59:59.434207+00:00
-- url     : https://prove2.me/theorems/754f6443-6064-5f54-a91a-373afbce6bc4
-- title:
--   Analysis: geometric Range undamped
-- statement:
--   The Analysis construction uses the geometric Range undamped property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/CoreParameters.lean#L113-L119
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/CoreParameters.lean#L113-L119

import Definitions.hex_d5.hex_3e.Def_FourierJacobi_Algebra_UnitaryFinite
import Definitions.hex_56.hex_31.Def_FourierJacobi_Analysis_ValuationSeries
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Algebra

theorem FourierJacobi.Analysis.geometricRange_undamped {t : ℝ} {d U V : ℂ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (hd₀ : t < ‖d‖) (hd₁ : ‖d‖ ≤ 1)
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) :
    GeometricRange (t : ℂ) d U V 1 := by sorry
