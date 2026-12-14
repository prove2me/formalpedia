-- Prove2me | Theorems.hex_82.hex_8f.Thm_PauliPureTomo_claim_7
-- name    : PauliPureTomo.claim_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:14.313489+00:00
-- url     : https://prove2.me/theorems/828fdf3c-fb80-5322-b33e-feacc04d565a
-- title:
--   Claim 7 — noisy search for a unimodal regularized Lipschitz function
-- statement:
--   There is an absolute constant $C>0$ such that the following holds. Let $I=[L,R]$ with $0\le R-L\le10$ and $\eta>0$. There is an adaptive algorithm (depending on $L,R,\eta$ only) making at most $C(1+\log(1+1/\eta))=O(\log(1/\eta))$ queries such that, for every continuous function $g$ that is unimodal (valley-shaped), $16$-regularized and $10$-Lipschitz on $I$, and every oracle whose answers $\tilde g(t)$ satisfy $|\tilde g(t)-g(t)|\le\eta$ at every queried $t\in I$, it returns a point $\hat t\in I$ with
--   $$g(\hat t)\le\inf_{t\in I}g(t)+C\eta .$$
--
--   Differences from the source:
--   - reading: $O(\log(1/\eta))$ queries → at most $C(1+\log(1+1/\eta))$ queries, the same absolute $C$ as in the error bound; reason: positive for every $\eta>0$ and $\sim\log(1/\eta)$ as $\eta\to0$; one constant for both bounds is equivalent to two
--   - reading: “oracle access to estimates”, “there is an adaptive algorithm” → a deterministic adaptive strategy fixed before $g$, succeeding against every answer sequence within $\eta$ at the queried points of $I$; reason: the algorithm cannot know $g$ (else it needs no queries); repeated queries may receive different answers
--   - reading: “unimodal” → valley-shaped (`IsValleyOn`); reason: the proof (p. 25) uses “some minimizer of $g|_J$ lies in …”, true only for the valley shape
--   - encoding: $g$ continuous, Lipschitz, regularized “on $I$” → `ContinuousOn`, `LipschitzOnWith 10`, `IsRegularizedOn 16` on $[L,R]$, $g$ a function on $\mathbb R$; reason: values outside $I$ never enter the statement
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Claim 7, p. 10 (proof pp. 25–26)

import Mathlib
import Definitions.hex_cd.hex_c2.Def_PauliPureTomo_QueryAlg
import Definitions.hex_20.hex_90.Def_PauliPureTomo_IsRegularizedOn

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo

/-- Claim 7 (noisy search), arXiv:2601.04444v2, p. 10. The absolute constant `C` comes first;
the algorithm may depend on the interval `[L, R]` and on `η`, not on `g`; it must succeed
against every sequence of answers within `η` of `g` at the queried points of `I`. -/
theorem claim_7 :
    ∃ C : ℝ, 0 < C ∧ ∀ L R η : ℝ, L ≤ R → R - L ≤ 10 → 0 < η →
      ∃ A : QueryAlg, (A.numQueries : ℝ) ≤ C * (1 + Real.log (1 + 1 / η)) ∧
        ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc L R) → IsValleyOn g (Set.Icc L R) →
          IsRegularizedOn 16 g (Set.Icc L R) → LipschitzOnWith 10 g (Set.Icc L R) →
          ∀ a : ℕ → ℝ, A.Admissible g (Set.Icc L R) η a →
            A.result a ∈ Set.Icc L R ∧
              g (A.result a) ≤ sInf (g '' Set.Icc L R) + C * η := by sorry

end PauliPureTomo
