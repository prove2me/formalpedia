-- Prove2me | Theorems.hex_54.hex_4b.Thm_HypergraphUnreliability_FPRAS_Discrete_sample_unbiased
-- name    : HypergraphUnreliability.FPRAS.Discrete.sample_unbiased
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:59:46.171356+00:00
-- url     : https://prove2.me/theorems/544bf3a5-f84e-4384-ae3a-b6660d5d9369
-- title:
--   One discrete sample is an unbiased estimator of $u_H(p')$
-- statement:
--   Let $x$ be an input with comparison failure probabilities $p'_e=y_e^{2L}$, where $y_e=k_e/2^Q$. Under fair bits the expectation of one sample $Y$ of the discrete protected-pair sampler is exactly the unreliability of the hypergraph at $p'$:
--   $$\mathbb E[Y]\ =\ u_H(p').$$
--
--   This is the discrete form of the importance-sampling identity of §4 (Definition 4.2 and the likelihood identity (5.2)). For a pair $w$, the protected chain differs from the plain contraction chain only on the killing copies of $w$, which it suppresses. The plain chain rings each copy with probability $1-y_e$ per step. Multiplying the weight by $y_e$ on each suppressed copy corrects for the suppression. In the plain chain the final partition is the partition into components of the edges that ever ring, and an edge rings with probability $1-p'_e$. Summing the inverse multiplicity $1/\binom K2$ over the surviving pairs gives $\mathbf 1\{K\ge2\}$. Its expectation is $u_H(p')$.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, Definition 4.2 (p. 6), likelihood identity (5.2) (p. 7), Theorem 5.2; here for the discrete sampler.

import Mathlib
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS

theorem Discrete.sample_unbiased (x : RawInstance) :
    fairExpect (Discrete.sampleBits x) (fun ω => ((Discrete.sampleValue x (tapeBit ω) 0 : ℚ) : ℝ)) =
      Discrete.compTarget x := by sorry

end HypergraphUnreliability.FPRAS
