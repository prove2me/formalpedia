-- Prove2me | Theorems.hex_d4.hex_da.Thm_ExPostPrivacy_brownian_start_density
-- name    : ExPostPrivacy.brownian_start_density
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:38:52.016276+00:00
-- url     : https://prove2.me/theorems/d4da956f-a247-5f81-8aa1-b5502ec0ee8b
-- title:
--   Change of mean for a deterministic Brownian observation
-- statement:
--   At a fixed positive time $s$ the law of $a+B_s$ for a vector of independent standard Brownian motions has density $p_a(s,x)/p_0(s,x)$ relative to the law of a standard Gaussian vector multiplied by $\sqrt s$.
-- source:
--   Supporting result for Whitehouse et al. https://arxiv.org/pdf/2206.07234 Appendix B, Lemma B.5. The reference-walk convention includes tied observation times.

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem brownian_start_density {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (hB : VectorBM B μ) (s : ℝ≥0)
    (hs : 0 < s) (a : Vec d) :
    let γ := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
    μ.map (fun w => a + B s w) = (γ.map (fun z => Real.sqrt (s : ℝ) • z)).withDensity
      (fun x => ENNReal.ofReal (normalAt a s x / normalAt 0 s x)) := by sorry

end ExPostPrivacy
