-- Prove2me | Theorems.hex_c3.hex_67.Thm_FourierJacobi_Analysis_hasSum_i1_source_case1
-- name    : FourierJacobi.Analysis.hasSum_i1_source_case1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:40:22.235705+00:00
-- url     : https://prove2.me/theorems/c367158a-2ff8-5973-b0f8-be4781cd98b2
-- title:
--   Analysis: has Sum i1 source case1
-- statement:
--   The Analysis construction uses the has Sum i1 source case1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I1SourceRows.lean#L10-L17
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I1SourceRows.lean#L10-L17

import Definitions.hex_34.hex_e5.Def_FourierJacobi_Analysis_I1Assembly
import Definitions.hex_44.hex_37.Def_FourierJacobi_Analysis_I1SourceRows
set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Algebra
set_option linter.unusedSimpArgs false

theorem FourierJacobi.Analysis.hasSum_i1_source_case1 (q t d U V T : ℂ)
    (ht : t ≠ 0) (hd : d ≠ 0) (hq0 : q ≠ 0) (hq1 : q-1 ≠ 0)
    (hqt : q*t^2=1) (h : GeometricRange t d U V T) :
    HasSum (fun p : I1Cell 0 => masterTerm q t d U V T 1 p.val)
      (regionTerms t d (T*U) (T*V) 10) := by sorry
