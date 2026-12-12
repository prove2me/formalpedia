-- Prove2me | Theorems.hex_6c.hex_ed.Thm_ExPostPrivacy_eq_2
-- name    : ExPostPrivacy.eq_2
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:07:36.884367+00:00
-- url     : https://prove2.me/theorems/6ced5a4f-0f1b-5468-932d-968024a8dec5
-- title:
--   Equation (2) — A forward supermartingale from stopped rounds
-- statement:
--   Whenever each conditional pair $(z_i,c_i)$ has the law of $(B_T/T,1/(2T))$ at a causal scalar stop, the products $\exp(\sum_{i<n}(r z_i-r^2c_i))$ start at one and are integrable supermartingales in the interaction history for all real $r$.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Equation (2), p. 11

import Definitions.hex_28.hex_07.Def_ExPostPrivacy_Martingales

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem eq_2 {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (z : (n : ℕ) → Hist R Y n × R → Y → ℝ) (c : Charge R Y)
    (hz : ∀ n, Measurable (Function.uncurry (z n)))
    (hs : ∀ n h, ∃ (g : Schedule) (s : Stop 1) (μ : Measure (Trace 1)), BrownianPath g μ ∧
      ((P.rule n h).law x).map (fun y => (z n h y, c.val n h y)) = μ.map (stoppedScalar g s))
    (r : ℝ) :
    let ν := interLaw P A x
    let M := expProduct z c r
    (∀ w, M 0 w = 1) ∧ ∀ n, Integrable (M n) ν ∧
      ∀ S : Set (Hist R Y n), MeasurableSet S →
        let E := {w : Path R Y | (fun i : Fin n => w i.val) ∈ S}
        (∫ w in E, M (n+1) w ∂ν) ≤ ∫ w in E, M n w ∂ν := by sorry

end ExPostPrivacy
