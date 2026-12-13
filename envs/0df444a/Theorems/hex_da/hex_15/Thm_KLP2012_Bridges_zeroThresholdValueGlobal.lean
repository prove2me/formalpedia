-- Prove2me | Theorems.hex_da.hex_15.Thm_KLP2012_Bridges_zeroThresholdValueGlobal
-- name    : KLP2012.Bridges.zeroThresholdValueGlobal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:00:05.769663+00:00
-- url     : https://prove2.me/theorems/da15d478-ced4-513b-b4fa-1519183f9ad8
-- title:
--   Global scale representation of the zero-threshold value
-- statement:
--   Combine the positive-reserve formula and the zero extension. At the origin, simplify the denominator using integration by parts and insert both scale origin values.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.zeroThresholdValueGlobal {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q p r : ℝ) (hδ : KLP2012.Standing X δ) (hq : 0<q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : KLP2012.IsScale (fun θ=>X.ψ θ-δ*θ) q V)
    (hp : KLP2012.IsRoot X.ψ q p)
    (hr : KLP2012.IsRoot (fun θ=>X.ψ θ-δ*θ) q r) :
    KLP2012.refractionValue V W q δ r 0 = fun x=> (δ/r)*V x+(-δ)*Wbar V x  := by sorry
