-- Prove2me | Theorems.hex_b4.hex_cf.Thm_GaussRepeaterNoGo_finite_input_weighted_choi_instrument
-- name    : GaussRepeaterNoGo.finite_input_weighted_choi_instrument
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T07:30:21.756836+00:00
-- url     : https://prove2.me/theorems/b4cfbbf4-2b7f-5cdc-881c-bef51a09005a
-- title:
--   Finite-input weighted Choi reconstruction of a continuous-record instrument
-- statement:
--   Let $A$ be a finite input basis and $B$ an output basis, with real weights $w_u\ne0$ for $u\in A$. For each record $x$ in a measure space, let $J_x$ be an entrywise measurable family of almost surely positive trace-class operators on the basis $A\times B$. Assume the scalar marginal coefficients $x\mapsto\sum_{j\in B}(J_x)_{(u,j),(v,j)}$ are integrable and their integrals are $w_u^2$ when $u=v$ and zero otherwise. Then the maps with coefficients
--   $$(T_x(X))_{i,j}=\sum_{u,v\in A}\frac{X_{u,v}(J_x)_{(u,i),(v,j)}}{w_u w_v}$$
--   form an instrument. In particular, the conclusion includes complete positivity on finite ancillary systems for almost every outcome and normalization with respect to the given record measure. This is the finite-input Choi reconstruction used to convert branch operators into conditional encoder maps.
-- source:
--   https://arxiv.org/html/2606.05097v2, proof of Theorem 1, Choi–Jamiołkowski instrument reconstruction

import Mathlib
import Definitions.hex_ec.hex_89.Def_GaussRepeaterNoGo_Bosonic

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass)

namespace GaussRepeaterNoGo

theorem finite_input_weighted_choi_instrument {A B Ω : Type}
    [Fintype A] [DecidableEq A] [MeasureSpace Ω]
    (w : A → ℝ) (hw : ∀ u, w u ≠ 0) (J : Ω → Matrix (A × B) (A × B) ℂ)
    (hJmeas : ∀ i j, Measurable (fun x => J x i j))
    (hJ : ∀ᵐ x, IsTraceClass (J x) ∧ (J x).PosSemidef)
    (hTrace : ∀ u v, Integrable (fun x => ∑' j : B, J x (u,j) (v,j)))
    (hMean : ∀ u v, (∫ x, ∑' j : B, J x (u,j) (v,j)) =
      if u = v then (w u : ℂ) * (w u : ℂ) else 0) :
    IsInstrument (fun x (X : Matrix A A ℂ) (i j : B) =>
      ∑ u, ∑ v, ((w u : ℂ) * (w v : ℂ))⁻¹ * X u v * J x (u,i) (v,j)) := by sorry

end GaussRepeaterNoGo
