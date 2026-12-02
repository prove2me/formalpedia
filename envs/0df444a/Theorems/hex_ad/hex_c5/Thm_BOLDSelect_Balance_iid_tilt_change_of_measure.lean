-- Prove2me | Theorems.hex_ad.hex_c5.Thm_BOLDSelect_Balance_iid_tilt_change_of_measure
-- name    : BOLDSelect.Balance.iid_tilt_change_of_measure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:55:26.162752+00:00
-- url     : https://prove2.me/theorems/adc570ca-c23a-562c-a57c-23e553a36866
-- title:
--   Exponential tilting: $F^{\otimes m}(A)=\int_A c^m e^{-l\sum_i y_i}\,dF_l^{\otimes m}$
-- statement:
--   **Exponential change of measure for i.i.d. samples (the tilting step of the large-deviations lower bound).**
--
--   Let $F$ be a probability distribution on $\mathbb R$, and let $l\in\mathbb R$ be such that the moment generating function $c=\mathbb E\,e^{lW}=\int e^{lw}\,F(dw)$ is finite. Let
--   $$F_l(dw)=\frac{e^{lw}}{c}\,F(dw)$$
--   be the exponentially tilted law. For $m$ i.i.d. samples $y=(y_1,\dots,y_m)$, the product law $F^{\otimes m}$ has density
--   $$\frac{dF^{\otimes m}}{dF_l^{\otimes m}}(y)=c^m\exp\Big(-l\sum_{i=1}^my_i\Big)$$
--   with respect to the product of the tilted laws, i.e. for every measurable set $A\subseteq\mathbb R^m$,
--   $$F^{\otimes m}(A)=\int_A c^m e^{-l\sum_iy_i}\,F_l^{\otimes m}(dy).$$
--
--   The Gärtner–Ellis (Cramér) theorem that the paper uses on p. 3370 to derive the pairwise rate (4) has two halves. The upper bound is the Chernoff bound (`pairwise_chernoff_bound`, `pairwise_ldp_upper_bound`). The lower bound is obtained by tilting: under $F_l$, the sample mean concentrates at the tilted mean $\Psi'(l)$, and the density above converts this into a lower bound $e^{-m(l\Psi'(l)-\Psi(l))}$ for the original probability, where $\Psi(l)=\log c$. This theorem is the exact change-of-measure identity behind that argument.
--
--   **Formalization Note.** $F_l$ is Mathlib's `F.tilted (fun w => l * w)`, product laws are `Measure.pi`, and the density is attached with `withDensity`. The finiteness of $c$ is the integrability of $w\mapsto e^{lw}$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: the Gärtner–Ellis theorem applied to derive eq. (4) (lower-bound half, via exponential change of measure; Dembo and Zeitouni 2009, Section 2.2, proof of Cramér's theorem)

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem iid_tilt_change_of_measure (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℝ)
    (hl : Integrable (fun w => Real.exp (l * w)) F) (m : ℕ) :
    Measure.pi (fun _ : Fin m => F) =
      (Measure.pi (fun _ : Fin m => F.tilted (fun w => l * w))).withDensity
        (fun y => ENNReal.ofReal ((∫ w, Real.exp (l * w) ∂F) ^ m *
          Real.exp (-(l * ∑ i, y i)))) := by sorry

end BOLDSelect.Balance
