-- Prove2me | Theorems.hex_7e.hex_fa.Thm_EfficientQHT_theorem_60
-- name    : EfficientQHT.theorem_60
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:28:26.499082+00:00
-- url     : https://prove2.me/theorems/7efa0a9f-12f1-5d0c-a9b9-93c8fb2f6be7
-- title:
--   Theorem 60 · Tolerant low-degree testing
-- statement:
--   For Boolean functions distinguish mass at least $1-a$ through total degree $d$ from mass below $1-b$, for $0<a<b<1$. Use $O(\log(1/\delta)/(b-a)^2)$ independent one-query readouts with error at most $\delta$. Since the statistic counts low-degree outcomes, compare it with $1-(a+b)/2$. This corrects the tail threshold printed in line 7.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, §5.3.2, Algorithm 5 and Theorem 60

import Mathlib
import Definitions.hex_3d.hex_7c.Def_EfficientQHT_Gaussian
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership EfficientQHT

theorem EfficientQHT.theorem_60 :
    ∃ C : ℝ, 0 < C ∧ ∀ n P d : ℕ, 0 < n →
      ∀ a b δ : ℝ, 0 < a → a < b → b < 1 → 0 < δ → δ ≤ 1/2 →
        ∃ (q m r : ℕ) (U : Experiment (n*q) m) (out : Fin (n*q) ↪ Fin m),
          0 < q ∧ d < 2^q ∧ U.queryCount 0 = 1 ∧ 0 < r ∧
          (r:ℝ) ≤ C*Real.log (1/δ)/(b-a)^2 ∧
          ∀ f : Point n → Bool, Measurable f → cells P f →
            let p := eventProb (trials (r:=r) (born U (phaseQuery q f)))
              (acceptsLow d a b (readIndex n q out))
            (1-a ≤ lowMass d f → 1-δ ≤ p) ∧ (lowMass d f < 1-b → p ≤ δ) := by sorry
