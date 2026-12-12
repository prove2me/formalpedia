-- Prove2me | Theorems.hex_78.hex_90.Thm_ExPostPrivacy_laplace_terminal_weight
-- name    : ExPostPrivacy.laplace_terminal_weight
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:33:40.995704+00:00
-- url     : https://prove2.me/theorems/7890085a-c82d-50ca-8783-bf03e32b94bb
-- title:
--   Change of location for a prefix with independent increments and Laplace endpoint
-- statement:
--   Fix an index n. Assume the reverse differences through n and the endpoint are independent under a path probability law, and the endpoint has product Laplace law at a positive scale t. Translating every observation by a constant vector changes the clipped prefix law by the ratio of the two translated endpoint densities. Earlier differences can have arbitrary distributions, including atoms.
-- source:
--   Supporting result for the textbook, based on Ligett et al. https://arxiv.org/pdf/1705.10829 Algorithm 1 and Whitehouse et al. https://arxiv.org/pdf/2206.07234 Appendix D. The infinite-grid formulation extends the finite construction.

import Definitions.hex_43.hex_52.Def_ExPostPrivacy_Terminal

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem laplace_terminal_weight {d : ℕ} (μ : Measure (Trace d))
    [IsProbabilityMeasure μ] (n : ℕ) (t : ℝ) (ht : 0 < t)
    (hi : iIndepFun (parts (d := d) n) μ)
    (he : μ.map (fun w => w n) = Measure.pi (fun _ : Fin d => PrivLearn.Generic.laplace t))
    (a b : Vec d) :
    (shifted μ a).map (clip n) = ((shifted μ b).map (clip n)).withDensity
      (fun y => ENNReal.ofReal (Real.exp ((taxicab (y n - b) - taxicab (y n - a)) / t))) := by sorry

end ExPostPrivacy
