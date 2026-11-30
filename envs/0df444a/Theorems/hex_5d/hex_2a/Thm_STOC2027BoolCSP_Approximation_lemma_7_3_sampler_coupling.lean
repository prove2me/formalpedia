-- Prove2me | Theorems.hex_5d.hex_2a.Thm_STOC2027BoolCSP_Approximation_lemma_7_3_sampler_coupling
-- name    : STOC2027BoolCSP.Approximation.lemma_7_3_sampler_coupling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:55:21.776518+00:00
-- url     : https://prove2.me/theorems/5d2ac5e9-de6b-55fc-9073-a4a56797ddea
-- title:
--   Lemma 7.3 (coupling): $\mathbb E|Z-\widetilde Z_b|\le 20\sqrt b\,2^{-b}$ for the explicit sampler
-- statement:
--   Fix an integer $b\ge2$ and let $\widetilde Z_b$ be the output of the explicit certified-bisection sampler of Lemma 7.3 (definition `STOC2027BoolCSP_Approximation_Sampler`), a rational function of $b$ independent unbiased bits. Then there is a probability measure $\pi$ on $\mathbb R^2$, i.e. a coupling $(Z,\widetilde Z_b)$, such that
--
--   1. the first marginal of $\pi$ is $N(0,1)$ and the second is the law of $\widetilde Z_b$ (the uniform average of the point masses at the $2^b$ outputs);
--   2. $|Z-\widetilde Z_b|$ is integrable and
--   $$\mathbb E\,|Z-\widetilde Z_b|\ \le\ 20\sqrt b\,2^{-b};$$
--   3. for every $N$, the product of $N$ independent copies of $\pi$ has first marginals $N(0,1)^{\otimes N}$, second marginals the $N$-fold product of the law of $\widetilde Z_b$, and the same bound for every coordinate.
--
--   This is equation (36) together with the final sentence of Lemma 7.3 ("different calls can use independent copies of this coupling"), for the explicit sampler.
-- source:
--   Zheng, He, Xie, Approximation and Even Arity Hardness for Boolean Constraint Satisfaction, STOC 2027 submission #40, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/40.pdf, Section 7.3, Lemma 7.3 and its proof, equation (36), printed pp. 15-16

import Mathlib
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine
import Definitions.hex_82.hex_92.Def_STOC2027BoolCSP_Approximation_Sampler

open MeasureTheory ProbabilityTheory

namespace STOC2027BoolCSP.Approximation

/-- Lemma 7.3, probabilistic part (equation (36), printed p. 15): for every `b ≥ 2` the law of the
explicit sampler output `Z̃_b = sampleOut b` (a function of `b` unbiased bits) admits a coupling with
`Z ∼ N(0,1)` such that `E|Z − Z̃_b| ≤ 20 √b 2^{-b}`, and independent calls admit the product of
independent copies of this coupling. -/
theorem lemma_7_3_sampler_coupling (b : ℕ) (hb : 2 ≤ b) :
    ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
      π.map Prod.fst = gaussianReal 0 1 ∧ π.map Prod.snd = seedLaw b (Sampler.sampleOut b) ∧
      Integrable (fun p : ℝ × ℝ => |p.1 - p.2|) π ∧
      ∫ p, |p.1 - p.2| ∂π ≤ 20 * Real.sqrt b * (2 : ℝ) ^ (-(b : ℤ)) ∧
      ∀ N : ℕ,
        (Measure.pi fun _ : Fin N => π).map (fun ω j => (ω j).1) =
            Measure.pi (fun _ : Fin N => gaussianReal 0 1) ∧
        (Measure.pi fun _ : Fin N => π).map (fun ω j => (ω j).2) =
            Measure.pi (fun _ : Fin N => seedLaw b (Sampler.sampleOut b)) ∧
        ∀ j : Fin N, ∫ ω, |(ω j).1 - (ω j).2| ∂(Measure.pi fun _ : Fin N => π) ≤
            20 * Real.sqrt b * (2 : ℝ) ^ (-(b : ℤ)) := by sorry

end STOC2027BoolCSP.Approximation
