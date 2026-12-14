-- Prove2me | Theorems.hex_a6.hex_ce.Thm_GaussRepeaterNoGo_faithful_two_mode_squeezed_probe
-- name    : GaussRepeaterNoGo.faithful_two_mode_squeezed_probe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:13:50.291412+00:00
-- url     : https://prove2.me/theorems/a6ce74dd-9055-592b-8757-4fbc764a023b
-- title:
--   Faithful two-mode squeezed probe with its Gaussian Weyl characteristic
-- statement:
--   For every $0<r<1$, the two-mode squeezed vector $\sqrt{1-r^2}\sum_{m\ge0}r^m|m,m\rangle$ defines a density on the full Fock space. The first-mode marginal has occupation weights $(1-r^2)r^{2m}$ and each is strictly positive. In the quadrature convention with vacuum covariance $I$, its Weyl characteristic function on probes $q,p\in\mathbb R^2$ is
--   $$\exp\!\left[-\frac{(1+r^2)(\|q\|^2+\|p\|^2)+4r(q_0q_1-p_0p_1)}{4(1-r^2)}\right].$$
--   The marginal is faithful, so this Gaussian state provides nonzero weights for every Fock-basis corner in weighted Choi reconstruction.
-- source:
--   https://arxiv.org/html/2606.05097v2, proof of Theorem 1, initial two-mode squeezed vacuum probe

import Mathlib
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorCharacteristic)

namespace GaussRepeaterNoGo

theorem faithful_two_mode_squeezed_probe (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ ρ : State (Occupation (Fin 2)),
      (∀ u v, ρ.coefficients u v =
        (if u 0 = u 1 ∧ v 0 = v 1 then (((1-r^2) * r^(u 0 + v 0) : ℝ) : ℂ) else 0)) ∧
      (∀ m : ℕ, (∑' j : ℕ, (ρ.coefficients ![m,j] ![m,j]).re) = (1-r^2) * (r^2)^m ∧
        0 < (1-r^2) * (r^2)^m) ∧
      (∀ t : Fin 2 ⊕ Fin 2 → ℝ,
        oscillatorCharacteristic ρ.coefficients
          (fun a : Fin 2 × Fin 2 => if a.2 = 0 then t (Sum.inl a.1) else t (Sum.inr a.1)) =
          Complex.exp ((-((1+r^2)*(t (Sum.inl 0)^2 + t (Sum.inl 1)^2 + t (Sum.inr 0)^2 + t (Sum.inr 1)^2) +
            4*r*(t (Sum.inl 0)*t (Sum.inl 1) - t (Sum.inr 0)*t (Sum.inr 1))) / (4*(1-r^2)) : ℝ) : ℂ)) := by sorry

end GaussRepeaterNoGo
