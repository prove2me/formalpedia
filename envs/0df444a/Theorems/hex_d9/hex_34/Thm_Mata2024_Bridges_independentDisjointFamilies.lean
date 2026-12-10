-- Prove2me | Theorems.hex_d9.hex_34.Thm_Mata2024_Bridges_independentDisjointFamilies
-- name    : Mata2024.Bridges.independentDisjointFamilies
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:29:41.100402+00:00
-- url     : https://prove2.me/theorems/d934217f-7b45-5dc5-9115-35754bb15665
-- title:
--   Independent Disjoint Families
-- statement:
--   Independent Disjoint Families. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem Mata2024.Bridges.independentDisjointFamilies {Ω I J K V : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace V]
    (P : Measure Ω) (X : I → Ω → V) (hX : ∀ i, Measurable (X i)) (hI : iIndepFun X P)
    (f : J → I) (g : K → I) (hfg : Disjoint (range f) (range g)) :
    IndepFun (fun ω j => X (f j) ω) (fun ω k => X (g k) ω) P := by sorry
