-- Prove2me | Theorems.hex_9c.hex_e1.Thm_Kyprianou_Ch07_levyExponent_splitAtOne
-- name    : Kyprianou.Ch07.levyExponent_splitAtOne
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:56:14.050215+00:00
-- url     : https://prove2.me/theorems/9ce1afd0-7254-5fbc-be76-4e5e19d741c1
-- title:
--   Lévy exponent splits at the cut 1: small jumps plus large jumps
-- statement:
--   Let $H$ be a nonnegative infinitely divisible random variable on a probability space $(\Omega, P)$ whose Laplace transform is governed by the Lévy–Khintchine exponent $d\theta + \int_{(0,\infty)} (1 - e^{-\theta x})\,\Pi_H(dx)$, where $d \geq 0$ is a drift and $\Pi_H$ is a Lévy measure on $\mathbb{R}$: it vanishes on $(-\infty, 0]$ and satisfies the integrability condition $\int_{(0,\infty)} (1 \wedge x)\,\Pi_H(dx) < \infty$. Assume moreover that the tail $\bar\Pi_H(x) = \Pi_H(x, \infty)$ is regularly varying at infinity with index $-\alpha$ for some $\alpha > 0$. This lemma splits the jump measure, and with it the Lévy exponent, at the cut point $1$. First, at the level of measures, the restriction of $\Pi_H$ to $(0, \infty)$ is the sum of its restrictions to the small-jump region $(0, 1]$ and the large-jump region $(1, \infty)$:
--
--   $$\Pi_H|_{(0,\infty)} = \Pi_H|_{(0,1]} + \Pi_H|_{(1,\infty)}.$$
--
--   Second, for every $\theta \geq 0$ the exponent integral splits over the same cut:
--
--   $$\int_{(0,\infty)} (1 - e^{-\theta x})\,\Pi_H(dx) = \int_{(0,1]} (1 - e^{-\theta x})\,\Pi_H(dx) + \int_{(1,\infty)} (1 - e^{-\theta x})\,\Pi_H(dx).$$
--
--   The cut point $x = 1$ is assigned to the small-jump side, matching the platform's normalised large-jump law, which is built from the restriction to $(1, \infty)$. The finiteness of the large-jump mass $\Pi_H(1, \infty)$ is not assumed separately: it follows from the Lévy integrability condition, since $1 \wedge x = 1$ on $(1, \infty)$. This is the first link of the small-jump / compound-Poisson decomposition of the infinitely divisible law in Kyprianou's Lemma 7.15: the small-jump factor inherits the drift $d\theta$ together with the first summand, while the second summand is the exponent of a compound Poisson factor driven by the large jumps.
--
--   Formalization Note: the statement carries the full ambient hypotheses of `Kyprianou.Ch07.infinitelyDivisibleRegularlyVaryingTail` verbatim, and its conclusion is the conjunction of the measure identity and the integral identity above, with Bochner integrals over the indicated sets.
-- source:
--   Kyprianou (2006), Introductory Lectures on Fluctuations of Levy Processes, Springer, Ch. 7, Sections 7.4 and 7.6; first decomposition step behind Lemma 7.15 (splitting the Lévy exponent at jump size 1).

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.levyExponent_splitAtOne
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (H : Omega → Real)
    (d alpha : Real) (PiH : Measure Real)
    (hHMeasurable : Measurable H)
    (hHNonnegative : ∀ᵐ omega ∂P, 0 ≤ H omega)
    (hD : 0 ≤ d)
    (hAlpha : 0 < alpha)
    (hPiPositiveSupport : PiH (Set.Iic (0 : Real)) = 0)
    (hPiLevy : (∫⁻ x : Real in Set.Ioi 0,
      ENNReal.ofReal (min 1 x) ∂PiH) < ⊤)
    (hLaplace : ∀ theta : Real, 0 ≤ theta →
       (∫ omega, Real.exp (-theta * H omega) ∂P) =
        Real.exp (-(d * theta +
          ∫ x : Real in Set.Ioi (0 : Real),
            (1 - Real.exp (-theta * x)) ∂PiH)))
    (hRegularPi : Kyprianou.Ch05.RegularlyVaryingAtInfinity
       (fun x : Real => (PiH (Set.Ioi x)).toReal) (-alpha)) :
    PiH.restrict (Set.Ioi (0 : Real)) =
        PiH.restrict (Set.Ioc (0 : Real) 1) + PiH.restrict (Set.Ioi (1 : Real)) ∧
      ∀ theta : Real, 0 ≤ theta →
        (∫ x : Real in Set.Ioi (0 : Real), (1 - Real.exp (-theta * x)) ∂PiH) =
          (∫ x : Real in Set.Ioc (0 : Real) 1, (1 - Real.exp (-theta * x)) ∂PiH) +
            ∫ x : Real in Set.Ioi (1 : Real), (1 - Real.exp (-theta * x)) ∂PiH := by
  sorry
