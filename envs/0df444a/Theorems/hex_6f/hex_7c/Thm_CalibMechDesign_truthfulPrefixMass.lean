-- Prove2me | Theorems.hex_6f.hex_7c.Thm_CalibMechDesign_truthfulPrefixMass
-- name    : CalibMechDesign.truthfulPrefixMass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:54:51.163366+00:00
-- url     : https://prove2.me/theorems/6f7cd19d-0ff0-5431-8670-498177251121
-- title:
--   Marginals of the truthful public-history law
-- statement:
--   Let $P_n(s,x)$ be the product of the prior, the i.i.d. type probabilities and the direct allocation probabilities along a truthful public history. These are probability laws. Summing over all extensions preserves the joint mass of any prefix:
--   $$\sum_{x:x|_k=h} P_n(s,x)=P_k(s,h).$$
--   The state marginal is the prior. Conditional on a state with positive probability, the type word has the product law $f^{\otimes n}$.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.1, finite public histories in (C.24)–(C.26), and Appendix D.3.1, recursive law of play, pp. 49–51, 69.

import Definitions.hex_0e.hex_d0.Def_CalibMechDesign_PrefixOccupation
open CalibMechDesign CalibMechDesign.PlayTable CalibMechDesign.PrefixOccupation Finset Classical Filter Topology

theorem CalibMechDesign.truthfulPrefixMass {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (Q : Chance Ω Θ A) (hQ : ∀ n s m a j, Q n s m a j ∈ stdSimplex ℝ A) :
    let P := mass p f Q
    (∀ n, (fun z : Ω × Word Θ A n => P n z.1 z.2) ∈ stdSimplex ℝ _) ∧
    (∀ k n (e : k ≤ n) (s : Ω) (h : Word Θ A k),
      ∑ x : Word Θ A n, (if take e x = h then P n s x else 0) = P k s h) ∧
    (∀ n s, ∑ x, P n s x = p s) ∧
    (∀ n (t : Fin n → Θ) (s : Ω), ∑ x : Word Θ A n, (if (fun i => (x i).1) = t then P n s x else 0) =
      p s * ∏ i, f (t i)) := by sorry
