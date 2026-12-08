-- Prove2me | Theorems.hex_6d.hex_0b.Thm_TCS500_Atlas_TCS5682
-- name    : TCS500.Atlas.TCS5682
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T18:02:32.009892+00:00
-- url     : https://prove2.me/theorems/6d0b8f6b-b299-5ed5-90e5-138e3980ef60
-- title:
--   One-dimensional piecewise-affine reachability (TCS-5682)
-- statement:
--   Is there a deterministic Turing machine that always halts and decides, given a one-dimensional rational piecewise-affine map $f:[0,1]\to[0,1]$ and rational points $s,t\in[0,1]$, whether
--   $$
--   \exists n\in\mathbb N,\qquad f^n(s)=t?
--   $$
--    The map is specified by finitely many rational linear guards and one rational affine expression on each guard, as defined below. The number of pieces is part of the input and is not bounded by a fixed constant. The procedure must reject malformed or invalid descriptions. On valid inputs it tests exact reachability after finitely many iterations, including zero.
--
--   ### Definitions and conventions
--
--   The domain is the closed real unit interval $[0,1]=\{x\in\mathbb R:0\le x\le1\}$, following the source's unit-cube convention in dimension one. An input specifies an integer $k\ge1$. For each $i\le k$, a piece $P_i\subseteq[0,1]$ is defined by a finite conjunction of inequalities $\alpha x<\beta$ or $\alpha x\le\beta$, with $\alpha,\beta\in\mathbb Q$, and its affine expression is $a_i x+b_i$, with $a_i,b_i\in\mathbb Q$. Negative or zero slopes are allowed. The input must satisfy
--   $$
--   \bigcup_{i=1}^{k}P_i=[0,1],\qquad a_i x+b_i=a_jx+b_j\quad(x\in P_i\cap P_j),\qquad 0\le a_ix+b_i\le1\quad(x\in P_i).
--   $$
--    These conditions make $f(x)=a_ix+b_i$ for $x\in P_i$ a total single-valued self-map. Pieces are intervals, possibly empty or singletons; strict versus non-strict inequalities specify endpoint ownership exactly. When pieces overlap their formulas must agree, rather than using an implicit priority between guards. The map need not be continuous, injective, monotone or contractive. No Bellman-operator promise is imposed. Each rational is encoded by a signed binary numerator and a positive binary denominator, and the finite lists of guards and coefficients use explicit delimiters. The numbers $s$ and $t$ are encoded the same way. All input validity conditions are finite rational linear conditions; the decision procedure must reject malformed or invalid descriptions. Define $f^0(s)=s$ and $f^{n+1}(s)=f(f^n(s))$, with $\mathbb N=\{0,1,2,\ldots\}$. Since the initial point and all affine coefficients are rational, every orbit point is rational, even though the map is defined on the real interval. Equality with $t$ is exact rational equality. One uniform machine must answer all finite inputs, regardless of coefficient bit lengths and piece count, with no oracle, random error or prescribed time bound. The number of iterations is existentially quantified and has no input-supplied upper bound.
--
--   ### Answer criterion
--
--   Give a complete Lean-checked proof of decidability or undecidability for the defined finite input language. An affirmative proof must provide a uniform terminating algorithm, correct for both reachable and unreachable rational targets and rejecting malformed or invalid inputs. A negative proof must establish that no total computable decider exists. Decidability for two pieces or another restricted class is partial unless extended to arbitrary finite piece counts; undecidability within such a subclass would suffice for a negative answer. Approaching the target arbitrarily closely, reaching an interval around it, bounded-horizon simulation or a theorem for two-dimensional maps does not settle the displayed exact one-dimensional question.
-- source:
--   TCS-5682, One-dimensional piecewise-affine reachability. https://vaclavrozhon.github.io/atlas/#TCS-5682
--   Varonka, Anton; Watanabe, Kazuki On Piecewise Affine Reachability with Bellman Operators 2025 MFCS 2025, published 20 August 2025; §1, p. 92:2, closed-unit-cube domain, rational point reachability and exact one-dimensional open statement; §2 assumptions on Bellman operators; Proposition 12, Theorems 22 and 31 are subclass results. https://doi.org/10.4230/LIPIcs.MFCS.2025.92
--   Faraz Ghahremani; Edon Kelmendi; Joël Ouaknine Reachability in Injective Piecewise Affine Maps 2023 Revised 17 March 2023; §1 definitions and Theorem 1.1 give decidability for injective maps with two half-open intervals; Theorem 3.2 concerns point-to-interval reachability in that subclass. https://arxiv.org/abs/2301.09752v2

import Definitions.hex_29.hex_6b.Def_TCS500_Target_5682

theorem TCS500.Atlas.TCS5682 :
    AtlasA.tcs5682 := by sorry
