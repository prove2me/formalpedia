-- Prove2me | Theorems.hex_62.hex_0d.Thm_AvramDividend_BailOut_classical_bridge
-- name    : AvramDividend.BailOut.classical_bridge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:32:04.903372+00:00
-- url     : https://prove2.me/theorems/620d980c-9e28-51f4-a1b4-a614e48f5acf
-- title:
--   Bridge: bail-out Lévy structure $\to$ classical Lévy structure (no upward jumps a.s.)
-- statement:
--   This is a comparison theorem between the two formalizations of a spectrally negative Lévy process used in the Avram–Palmowski–Pistorius dividend missions: the structure of the bail-out mission and the structure of the classical-dividend mission. The latter additionally requires, for **every** sample path, that there are no upward jumps.
--
--   Let $X$ be a spectrally negative Lévy process in the sense of the bail-out mission, with triplet $(c,\sigma,\nu)$ and Laplace exponent $\psi$, on a filtered probability space $(\Omega,\mathcal F,\mathbb F,P)$ satisfying the usual conditions. Then there is a process $\tilde X$ which is a spectrally negative Lévy process in the sense of the classical-dividend mission, with the same triplet $(c,\sigma,\nu)$, such that
--
--   $$P\bigl(\tilde X_t = X_t \text{ for all } t\ge 0\bigr)=1 .$$
--
--   Moreover:
--
--   1. the Laplace exponents agree: $\tilde\psi=\psi$;
--   2. $\tilde X$ has bounded variation if and only if $X$ has, and the infinitesimal drifts agree;
--   3. if $X$ satisfies the standing assumptions of the paper (no monotone paths, condition (3.3), $E|X_1|<\infty$), so does $\tilde X$;
--   4. $E[\tilde X_1]=\psi'(0+)$, the quantity $E[X_1]$;
--   5. the generators agree: for every $f$ and $x$, $\tilde\Gamma f(x)=\Gamma f(x)$, and the jump integrand $y\mapsto f(x+y)-f(x)-f'(x)y\mathbf 1_{\{|y|<1\}}$ is $\nu$-integrable in one formulation if and only if it is in the other;
--   6. for $q\ge0$, every $q$-scale function of $X$ (Laplace transform $1/(\psi(\theta)-q)$ for $\theta>\Phi(q)$) is a $q$-scale function of $\tilde X$ (Laplace transform $1/(\psi(\theta)-q)$ for every $\theta\ge0$ with $\psi(\theta)>q$).
--
--   The point is that the absence of upward jumps holds almost surely as a consequence of the Laplace transform: for $\theta=\sqrt n$ the Chernoff bound gives $P(\text{some increment over a grid cell of mesh } T/n \text{ exceeds }\varepsilon)\le n\,e^{T\psi(\sqrt n)/n-\varepsilon\sqrt n}\to0$, because $\psi$ grows at most quadratically, and a jump of size larger than $\varepsilon$ in $(0,T]$ is detected by all fine grids. Modifying $X$ on the resulting null set (which belongs to $\mathcal F_0$ by completeness) gives $\tilde X$.
--
--   This makes every result of the classical-dividend mission about scale functions, exit problems and reflected processes available for the bail-out mission.
--
--   **Formalization Note** The classical structure is `AvramDividend.Classical.SpectrallyNegativeLevy`; its scale-function predicate is `AvramDividend.Classical.IsScaleFunction`. The modification agrees with $X$ outside a single null set, simultaneously for all times.
-- source:
--   Avram, Palmowski, Pistorius, On the optimal dividend problem for a spectrally negative Lévy process, Ann. Appl. Probab. 17 (2007), arXiv:math/0702893, Section 2 and Section 3.1 (p. 4): spectrally negative Lévy process, Laplace exponent, scale functions (3.4), generator p. 14

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction

open MeasureTheory
open scoped NNReal ENNReal

namespace AvramDividend.BailOut

theorem classical_bridge {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) :
    ∃ L : AvramDividend.Classical.SpectrallyNegativeLevy P 𝓕,
      L.c = Lv.triplet.c ∧ L.σ = Lv.triplet.σ ∧ L.ν = Lv.triplet.ν ∧
      (∀ᵐ ω ∂P, ∀ t, L.X t ω = Lv.X t ω) ∧
      L.ψ = Lv.triplet.laplaceExponent ∧
      (L.BoundedVariation ↔ Lv.triplet.BoundedVariation) ∧
      L.drift = Lv.triplet.drift ∧
      (Lv.StandingAssumptions → L.Standing) ∧
      ∫ ω, L.X 1 ω ∂P = Lv.psiDerivZero ∧
      (∀ (f : ℝ → ℝ) (x : ℝ), L.generator f x = generator Lv.triplet f x) ∧
      (∀ (f : ℝ → ℝ) (x : ℝ), L.GeneratorIntegrable f x ↔
        Integrable (fun y => f (x + y) - f x - (if |y| < 1 then deriv f x * y else 0))
          Lv.triplet.ν) ∧
      (∀ (q : ℝ) (W : ℝ → ℝ), 0 ≤ q → Lv.triplet.IsScaleFunction q W →
        AvramDividend.Classical.IsScaleFunction L q W) := by sorry

end AvramDividend.BailOut
