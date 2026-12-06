-- Prove2me | Theorems.hex_98.hex_ed.Thm_ssc_d1_precision_path
-- name    : ssc_d1_precision_path
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:34.551526+00:00
-- url     : https://prove2.me/theorems/98edbcea-b944-5aa8-b6c0-c97edc598d21
-- title:
--   Inherited precision on a recursive contraction path
-- statement:
--   At depth d the actual precision computed from all ancestor interpolation nodes is at most the root edge and input precision budget times (1+40d(L+1)) times two to the previous packet exponent.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, input and child precisions. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_3a.hex_a0.Def_SscPrecisionPath

theorem ssc_d1_precision_path (L initial budget depth : ℕ) (edges : ℕ → ℕ)
    (node : ∀ j, Ssc.D1.Grid (Ssc.D1.packetLogSize L j)) (start : initial≤budget)
    (path : ∀ j<depth, edges j≤budget ∧ 0<Ssc.D1.phaseWidth L j ∧ Ssc.D1.packetLogSize L j≤L) :
    Ssc.D1.pathPrecision L initial edges node depth ≤
      budget*(1+40*depth*(L+1))*2^(Ssc.D1.previousPacketLog L depth) := by sorry
