-- Prove2me | Theorems.hex_62.hex_cd.Thm_Kyprianou_Ch08_StageB_mellin_positive_dilation
-- name    : Kyprianou.Ch08.StageB.mellin_positive_dilation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:32:34.002545+00:00
-- url     : https://prove2.me/theorems/62cdbed9-ae22-5939-b94f-dbbf7957133d
-- title:
--   Mellin change of variables on the positive half-line
-- statement:
--   For c>0 and an integrable positive-half-line Mellin weight, replacing G(u) by G(c*u) preserves integrability and scales its Mellin integral by c to the power minus nu.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.mellin_positive_dilation (G : ℝ → ℝ) (c ν : ℝ) (hc : 0 < c)
    (hI : IntegrableOn (fun u : ℝ => G u * u^(ν-1)) (Ioi 0)) :
    IntegrableOn (fun u : ℝ => G (c*u) * u^(ν-1)) (Ioi 0) ∧
    (∫ u in Ioi (0 : ℝ), G (c*u) * u^(ν-1)) =
      c^(-ν) * (∫ u in Ioi (0 : ℝ), G u * u^(ν-1)) := by sorry
