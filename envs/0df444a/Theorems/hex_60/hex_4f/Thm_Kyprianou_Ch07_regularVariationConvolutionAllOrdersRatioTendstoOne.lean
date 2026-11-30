-- Prove2me | Theorems.hex_60.hex_4f.Thm_Kyprianou_Ch07_regularVariationConvolutionAllOrdersRatioTendstoOne
-- name    : Kyprianou.Ch07.regularVariationConvolutionAllOrdersRatioTendstoOne
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T13:07:55.081852+00:00
-- url     : https://prove2.me/theorems/604f2a57-1bd3-564b-bf9a-32d0675d781f
-- title:
--   Lemma 7.13, all orders: the n-fold convolution tail ratio tends to one for every n ≥ 2
-- statement:
--   Let $\Pi_H$ be a Levy measure on $\mathbb{R}$ with no mass on $(-\infty, 0]$, with finite and positive mass on $(1, \infty)$, and with regularly varying tail $\bar\Pi_H(x) = \Pi_H((x, \infty))$ of index $-\alpha$ for some $\alpha > 0$. Let $\nu$ be the normalised large-jump law, namely $\Pi_H$ restricted to $(1, \infty)$ and renormalised to a probability measure, and write $\nu^{*n}$ for the $n$-fold convolution power of $\nu$.
--
--   $$ \frac{\nu^{*n}((x, \infty))}{n \, \nu((x, \infty))} \longrightarrow 1 \qquad (x \to \infty), \quad \text{for every } n \geq 2. $$
--
--   This packages the induction behind Kesten's one-big-jump estimate into a single all-orders statement: the base case $n = 2$ is the twofold convolution asymptotic, and each successive order follows from the preceding one by the convolution induction step. It is stated in exactly the form consumed by the fixed-order Kesten tail bound, which turns ratio convergence at every order $n \geq 2$ into a finite uniform envelope for each convolution tail.
-- source:
--   Kyprianou (2006), Chapter 7, Lemma 7.13 and proof, printed pp. 200-201. Packaging of the induction in Kyprianou.Ch07.regularVariationConvolutionStep_v2 over the base case Kyprianou.Ch07.regularVariationConvolutionTwofold_v2, in the exact hypothesis shape consumed by Kyprianou.Ch07.kestenEachOrderHasFiniteTailBound (Lemma 7.14 proof, pp. 201-202).

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.regularVariationConvolutionAllOrdersRatioTendstoOne
    (PiH : Measure Real) (alpha : Real)
    (hAlpha : 0 < alpha)
    (hPositiveJumpSupport : PiH (Set.Iic (0 : Real)) = 0)
    (hLargeFinite : PiH (Set.Ioi (1 : Real)) < ⊤)
    (hLargePositive : 0 < PiH (Set.Ioi (1 : Real)))
    (hRegular : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (PiH (Set.Ioi x)).toReal) (-alpha)) :
    let nu : Measure Real := largeJumpNormalisedLaw PiH;
    ∀ n : Nat, 2 ≤ n →
      Tendsto (fun x : Real =>
        ((convolutionPower nu n) (Set.Ioi x)).toReal /
          (((n : Nat) : Real) * (nu (Set.Ioi x)).toReal))
        atTop (nhds (1 : Real)) := by
  sorry
