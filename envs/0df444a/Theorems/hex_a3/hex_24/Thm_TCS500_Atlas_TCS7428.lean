-- Prove2me | Theorems.hex_a3.hex_24.Thm_TCS500_Atlas_TCS7428
-- name    : TCS500.Atlas.TCS7428
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:24.246575+00:00
-- url     : https://prove2.me/theorems/a324d54c-70b4-5deb-9300-fe54222993eb
-- title:
--   Commutativity of the full probabilistic powerdomain monad (TCS-7428)
-- statement:
--   Editorial subprobability variant: for all dcpos X,Y, all continuous subprobability valuations mu on X and nu on Y, and every Scott-continuous $f:X\times Y\to[0,\infty]$, must
--
--   $$
--   \int_X\!\left(\int_Y f(x,y)\,d\nu(y)\right)d\mu(x)=\int_Y\!\left(\int_X f(x,y)\,d\mu(x)\right)d\nu(y)\,?
--   $$
--
--    This is commutativity of the full continuous-subprobability valuation monad.
--
--   A dcpo is a partially ordered set in which each nonempty directed subset has a supremum. A directed set is one in which every finite subset has an upper bound within the set. A Scott-open subset is upward closed and, whenever a directed supremum belongs to it, contains an element of that directed set. A map is Scott-continuous when it is monotone and preserves directed suprema. X×Y has the componentwise dcpo order and its Scott topology; do not substitute a potentially different topological product of Scott spaces. The target [0,infinity] has its usual order and Scott topology.
--
--   A continuous subprobability valuation mu assigns a number in [0,1] to each Scott-open U, with mu(empty)=0, mu(X)≤1, monotonicity, modularity mu(U)+mu(V)=mu(U union V)+mu(U intersection V), and preservation of suprema of directed families of open sets. For a nonnegative Scott-continuous h define its integral by the layer-cake formula integral_0^infinity mu({x:h(x)>t}) dt, allowing infinity. Iterated integrals in the statement use this definition.
--
--   The monad orders valuations pointwise; its unit sends x to the Dirac valuation U↦1 if x∈U, zero otherwise. For a Scott-continuous kernel K:X→V(Y), extension maps mu to U↦integral_X K(x)(U)dmu(x). These definitions specify the same independence-interchange question through the displayed Fubini identity. All continuous valuations of total mass at most one are allowed, not just finite combinations of Dirac valuations or their directed-supremum closure, called minimal valuations. Choosing total mass at most one is an explicit specialization; the card does not claim equivalence with every unbounded-mass convention.
--
--   In a total-function representation, a valuation on opens may be evaluated on an arbitrary subset S by taking the supremum of its values on Scott-open subsets of S. This convention agrees with the original valuation on every Scott-open set. In particular it gives the displayed layer-cake formula on every Scott-continuous argument.
--
--   Give a complete Lean-checked proof of the displayed identity for the entire stated domain, or explicit dcpos, continuous subprobability valuations and a Scott-continuous integrand with different iterated integrals. A nonminimal valuation alone is not a counterexample, and commutativity proved only for minimal valuations does not settle the full class.
-- source:
--   TCS-7428, Commutativity of the full probabilistic powerdomain monad, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7428. Jean Goubault-Larrecq Is there any trouble with the probabilistic powerdomain monad?, Talk abstract, November 18, 2024. https://topology.lmf.cnrs.fr/is-there-any-trouble-with-the-probabilistic-powerdomain-monad/. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Models.lean (AtlasA.TCS7428).

import Definitions.hex_f6.hex_e0.Def_TCS500_A_Transducers

theorem TCS500.Atlas.TCS7428 :
    AtlasA.TCS7428 := by sorry
