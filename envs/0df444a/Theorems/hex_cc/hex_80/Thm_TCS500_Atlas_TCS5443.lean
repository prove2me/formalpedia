-- Prove2me | Theorems.hex_cc.hex_80.Thm_TCS500_Atlas_TCS5443
-- name    : TCS500.Atlas.TCS5443
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:49.143263+00:00
-- url     : https://prove2.me/theorems/cc80c4db-b98d-54eb-b328-9b745fee3c2b
-- title:
--   Polynomial-time density learning of Gaussian mixtures (TCS-5443)
-- statement:
--   Does there exist a uniform randomized algorithm that properly learns every mixture of at most $k$ nondegenerate Gaussian distributions on $\mathbb R^d$, to any fixed total-variation accuracy, in time polynomial jointly in $k$ and $d$? Precisely, is there one algorithm $A$ in the arithmetic model below such that, for every integer $t\ge3$, there are integers $C_t,a_t\ge1$ for which the following holds for all integers $k,d\ge1$ and all $P\in\mathcal G_{k,d}$? Given $k,d,t$ and independent samples from $P$, the algorithm uses at most $C_t(k+d)^{a_t}$ operations and outputs a description of $\widehat P\in\mathcal G_{k,d}$ satisfying
--
--   $$
--   \Pr[d_{\mathrm{TV}}(P,\widehat P)\le1/t]\ge2/3.
--   $$
--
--    The time bound holds on every execution and includes sampling and writing the output. Its constants are uniform over all mixture parameters. No polynomial dependence on $t$ is required: this card asks the source's joint polynomial dependence on the number of components and dimension at each fixed accuracy.
--
--   For a positive integer $d$, a nondegenerate Gaussian distribution $N(\mu,\Sigma)$ has mean $\mu\in\mathbb R^d$ and a symmetric positive-definite matrix $\Sigma\in\mathbb R^{d\times d}$. Positive definite means $v^{\mathsf T}\Sigma v>0$ for every nonzero $v\in\mathbb R^d$. Its density at $x\in\mathbb R^d$ is
--
--   $$
--   (2\pi)^{-d/2}(\det\Sigma)^{-1/2}\exp\!\left(-\tfrac12(x-\mu)^{\mathsf T}\Sigma^{-1}(x-\mu)\right).
--   $$
--
--    The class $\mathcal G_{k,d}$ consists of all distributions $P=\sum_{i=1}^k w_iN(\mu_i,\Sigma_i)$, where $w_i\ge0$, $\sum_iw_i=1$, and each component satisfies the preceding conditions. Zero weights allow fewer than $k$ components; repeated components are allowed. Means, covariance eigenvalues and component separation have no upper or lower promises beyond positive definiteness, and positive weights have no prescribed minimum. If $p,q$ are the densities of $P,Q$, their total variation distance is
--
--   $$
--   d_{\mathrm{TV}}(P,Q)=\tfrac12\int_{\mathbb R^d}|p(x)-q(x)|\,dx,
--   $$
--
--    where integration is with respect to Lebesgue measure. The learner has no access to the hidden component label or parameters. Each sampling request returns a fresh independent vector drawn from $P$. The output consists of $k$ weights, $k$ means and $k$ positive-definite covariance matrices, describing a valid member of the same class on every execution. This requirement is called proper learning. No correspondence between true and output components is required. The success probability is over all sampled vectors and the algorithm's independent fair random bits. Computational convention: $A$ is one finite program, with rational constants and no nonuniform advice, using exact real registers together with a Turing work tape. Allowed real operations are copying, addition, subtraction, multiplication, division by a nonzero value, square root of a nonnegative value, and order or equality comparisons; each costs one operation. Reading or writing a real register costs one operation; a sample vector costs $d$ operations. Each fair random bit and each ordinary tape step costs one operation. Integer inputs use binary encoding. Undefined arithmetic operations are forbidden. Each output scalar must be written and charged. No integration, optimization, density-evaluation or arbitrary-function oracle is available. The density formula defines the mathematical distribution, not an extra primitive of the program. This explicit arithmetic convention measures computation on real observations; it does not claim polynomial bit complexity for an unspecified finite-precision encoding.
--
--   The real registers include storage for observed scalar values. One concrete layout uses finitely many tapes of real cells, each with a head and unit-cost moves. A separate tape of bit values can hold the ordinary discrete work. At each fixed accuracy a sequential scan through all cells used so far costs at most the computation time so far, so changing between this layout and indexed registers preserves polynomial time in the number of components and the dimension.
--
--   Provide a complete Lean-checked proof of the algorithm-existence statement or of its logical negation in the stated model. An affirmative proof must establish validity of the proper output, total execution bound and uniform total-variation guarantee for every allowed mixture and every accuracy parameter. A negative proof must rule out all algorithms in the specified arithmetic model, rather than only statistical-query algorithms or one proposed method. A conditional hardness theorem must be identified with its additional hypothesis and does not by itself settle this unconditional yes/no target. Learning with a fixed number of components, recovering component parameters under separation assumptions, or returning only an arbitrary sampler does not establish the requested statement. The reciprocal-accuracy parameter belongs to the learning guarantee; it is not a single numerical answer to be approximated at the benchmark's default tolerance.
-- source:
--   TCS-5443, Polynomial-time density learning of Gaussian mixtures, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-5443. Mohammad Afzali; Hassan Ashtiani; Christopher Liaw Mixtures of Gaussians are Privately Learnable with a Polynomial Number of Samples, ALT 2024, pp. 47–73. Full paper: Definitions 2.4, 2.5 and 2.7, pp. 3–4; discussion on p. 6; Section 9.3. Proper density learning of unbounded positive-definite Gaussian components. The open question explicitly specifies polynomial dependence on k and d; the arithmetic-cost and fixed-accuracy conventions below make that question precise. https://proceedings.mlr.press/v237/afzali24a.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Gaussian.lean (Atlas500.B.tcs5443).

import Definitions.hex_b0.hex_77.Def_TCS500_B_Numerical

theorem TCS500.Atlas.TCS5443 :
    Atlas500.B.tcs5443 := by sorry
