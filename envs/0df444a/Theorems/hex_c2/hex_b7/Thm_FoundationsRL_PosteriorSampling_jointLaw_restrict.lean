-- Prove2me | Theorems.hex_c2.hex_b7.Thm_FoundationsRL_PosteriorSampling_jointLaw_restrict
-- name    : FoundationsRL.PosteriorSampling.jointLaw_restrict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:27.795379+00:00
-- url     : https://prove2.me/theorems/c2b79b93-cb4c-47ad-8ad5-8524e0707333
-- title:
--   Restricting the history of the joint law to its first rounds
-- statement:
--   Let $n\le m$. If $(M^\star,H^m)$ follows the joint law of the model and the first $m$ rounds of the policy, then $(M^\star,H^n)$, where $H^n$ consists of the first $n$ entries of $H^m$, follows the joint law of the model and the first $n$ rounds:
--
--   $$\mathbb P_m\circ (M,H^m)\mapsto(M,H^m_{1:n})^{-1}=\mathbb P_n.$$
--
--   This consistency of the joint laws is what lets a quantity of round $t$ be computed under the law of the first $t$ rounds.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §2.6, pp. 35–36 (proof of Proposition 6)

import Mathlib
import Definitions.hex_d4.hex_66.Def_FoundationsRL_PosteriorSampling_jointLaw

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory
open scoped ENNReal

namespace FoundationsRL.PosteriorSampling

theorem jointLaw_restrict {A : ℕ} (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (π : BanditPolicy A) {n m : ℕ} (hnm : n ≤ m) :
    (jointLaw μ π m).map (fun p => (p.1, fun s : Fin n => p.2 (Fin.castLE hnm s))) = jointLaw μ π n := by sorry

end FoundationsRL.PosteriorSampling
