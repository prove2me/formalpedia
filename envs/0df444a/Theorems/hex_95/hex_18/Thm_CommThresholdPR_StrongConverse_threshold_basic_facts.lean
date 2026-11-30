-- Prove2me | Theorems.hex_95.hex_18.Thm_CommThresholdPR_StrongConverse_threshold_basic_facts
-- name    : CommThresholdPR.StrongConverse.threshold_basic_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:12:17.269872+00:00
-- url     : https://prove2.me/theorems/95181274-6032-4c23-b307-54366d5a6a88
-- title:
--   Below the zero-error threshold: $L_{\rm out}\ge 1$ and $\operatorname{err}_\mu(R)\le 1$
-- statement:
--   Let $X,Y,A,B$ be nonempty finite sets, let $g$ be a total relation on $X\times Y\times A\times B$ and let $\mu$ be a probability distribution on $X\times Y$. Write $L_{\rm out}=\log_2(|A||B|)$, $\operatorname{IC}_\mu(g,0)$ for the zero-error information complexity and $\operatorname{err}_\mu(R)$ for the least error achievable with information cost at most $R$. If $0\le R<\operatorname{IC}_\mu(g,0)$, then
--
--   $$
--   L_{\rm out}\ge 1\qquad\text{and}\qquad \operatorname{err}_\mu(R)\le 1.
--   $$
--
--   The first bound holds because a relation with a single output pair is solved without error by a zero-message protocol, which would force $\operatorname{IC}_\mu(g,0)=0$. The second holds because errors are probabilities and a zero-message protocol has information cost $0\le R$. Both facts are used to simplify the explicit exponent in the proof of Theorem 3.1.
--
--   **Formalization Note** $\operatorname{IC}_\mu$ and $\operatorname{err}_\mu$ are the platform's guarded operational infima (`informationComplexity`, `errorAtRate`).
-- source:
--   Suruga, The Exact Communication Threshold for Parallel Repetition (STOC 2027 submission #304), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/304.pdf, p. 24, proof of Theorem 3.1 (first paragraph: 'We also have L_out = log(|A||B|) >= 1 ...' and the use of err_mu(R) <= 1 in (48), (51))

import Definitions.hex_42.hex_9a.Def_CommThresholdPR_StrongConverse_Simulation

namespace CommThresholdPR.StrongConverse

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
theorem threshold_basic_facts (g : TotalRelation X Y A B) (μ : PMF (X × Y))
    (R : ℝ) (hR : 0 ≤ R) (hbelow : R < informationComplexity g μ 0) :
    1 ≤ logOutput A B ∧ errorAtRate g μ R ≤ 1 := by sorry

end CommThresholdPR.StrongConverse
