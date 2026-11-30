-- Prove2me | Theorems.hex_63.hex_80.Thm_Auto_aux_integralFct_triple_integrable
-- name    : Auto.aux_integralFct_triple_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:17.745547+00:00
-- url     : https://prove2.me/theorems/638070c1-b867-5a4d-8877-60f298f8eba6
-- title:
--   Auto: aux integral Fct triple integrable
-- statement:
--   Integrability of the three-variable Fubini integrand in the positivity part of
--   `integralFct` (Lemma `Auto.integralFct`).
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1194-L1301
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1194-L1301

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u

theorem Auto.aux_integralFct_triple_integrable
    (psi : SchwartzMap ℝ ℝ) (s : ℝ) (hs : 0 < s)
    (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    Integrable (fun q : ℝ × (ℝ × ℝ) =>
      (f q.2.1 * aux_bf_realRescaled (s * q.1) (fun x => psi x) q.2.1) *
        (f q.2.2 * aux_bf_realRescaled (s * q.1) (fun x => psi x) q.2.2) * q.1⁻¹)
      ((volume.restrict (Set.Icc 1 2)).prod volume) := by sorry
