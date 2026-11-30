-- Prove2me | Theorems.hex_4d.hex_e0.Thm_BertsekasShreve_BorelFinite_prop7_46_umeasurable_lintegral
-- name    : BertsekasShreve.BorelFinite.prop7_46_umeasurable_lintegral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T07:46:18.720975+00:00
-- url     : https://prove2.me/theorems/4de0604d-e2fb-4020-810b-0e3612c1216b
-- title:
--   Proposition 7.46 — integrating a universally measurable function against a universally measurable kernel
-- statement:
--   Let $X$ be a measurable space and $Y$ a measurable space whose $\sigma$-algebra is countably generated (for instance a Borel space). Let $q(dy\mid x)$ be a **universally measurable stochastic kernel** on $Y$ given $X$: each $q(\cdot\mid x)$ is a probability measure on $Y$ and $x\mapsto q(B\mid x)$ is universally measurable for every measurable $B\subseteq Y$. If $f : X\times Y\to[0,\infty]$ is universally measurable, then the function
--   $$
--   \lambda(x)=\int_Y f(x,y)\,q(dy\mid x)
--   $$
--   is universally measurable on $X$.
--
--   This is the nonnegative case of Proposition 7.46 of Bertsekas–Shreve. It is the basic tool showing that iterated integrals of the cost along a policy (Eq. (4) of Chapter 8) are well defined and can be manipulated with the usual linearity and monotone convergence theorems.
--
--   **Formalization Note** Universal measurability is `UMeasurable` (measurability for the universal $\sigma$-algebra `universalSigma`), and the kernel is a `UMKernel`. The hypothesis that $Y$ is countably generated replaces the book's standing assumption that $Y$ is a Borel space.
-- source:
--   D. P. Bertsekas and S. E. Shreve, Stochastic Optimal Control: The Discrete-Time Case (1978), Chapter 7, Proposition 7.46, p. 175 (nonnegative case; cf. Lemma 7.28)

import Mathlib
import Definitions.hex_02.hex_1c.Def_BertsekasShreve_BorelFinite_Model

namespace BertsekasShreve.BorelFinite

open MeasureTheory

/-- **Proposition 7.46** (p. 175), nonnegative case. Let `q(dy|x)` be a universally measurable
stochastic kernel on `Y` given `X` (`Y` with a countably generated σ-algebra, e.g. a Borel space)
and let `f : X × Y → [0, ∞]` be universally measurable. Then `x ↦ ∫ f(x, y) q(dy|x)` is
universally measurable. -/
theorem prop7_46_umeasurable_lintegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y]
    (q : UMKernel X Y) (f : X × Y → ENNReal) (hf : UMeasurable f) :
    UMeasurable (fun x => ∫⁻ y, f (x, y) ∂(q.toFun x)) := by sorry

end BertsekasShreve.BorelFinite
