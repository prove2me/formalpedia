-- Prove2me | Theorems.hex_61.hex_70.Thm_FourierJacobi_Analysis_paperExplicitHaarCore_eq_paperE
-- name    : FourierJacobi.Analysis.paperExplicitHaarCore_eq_paperE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:38:41.434045+00:00
-- url     : https://prove2.me/theorems/617034e8-28a5-5430-a5ca-89553d3c19df
-- title:
--   Analysis: paper Explicit Haar Core eq paper E
-- statement:
--   The actual unscaled Haar core is evaluated first.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/HaarLimits.lean#L64-L72
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/HaarLimits.lean#L64-L72

import Definitions.hex_a4.hex_e3.Def_FourierJacobi_Analysis_HaarCoreAssembly
import Definitions.hex_ed.hex_5e.Def_FourierJacobi_Analysis_HaarLimits
set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Algebra FourierJacobi.Valuations FourierJacobi.Measure
open MeasureTheory Filter
open scoped Topology
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
local notation "qK" => (residueCardinality K : ℝ)

theorem FourierJacobi.Analysis.paperExplicitHaarCore_eq_paperE
    (a b d : ℂ) (hq : 2 < qK) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hd₀ : inverseSqrt qK < ‖d‖) (hd₁ : ‖d‖ ≤ 1)
    (ha₁ : a ≠ 1) (hb₁ : b ≠ 1) (hab : a ≠ b) (hab₁ : a * b ≠ 1)
    (π : Kˣ) (hπ : localFieldValuation K (π : K) = (1 : WithTop ℤ)) :
    paperExplicitHaarCore K a b d 1 π = paperE qK a b d := by sorry
