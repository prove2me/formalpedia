-- Prove2me | Theorems.hex_4d.hex_2c.Thm_TCS500_Atlas_TCS7507
-- name    : TCS500.Atlas.TCS7507
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:24.389589+00:00
-- url     : https://prove2.me/theorems/4d2cf107-6063-5129-a539-11fa06a2cd36
-- title:
--   Constant-factor truthful subadditive combinatorial auctions (TCS-7507)
-- statement:
--   Is there a polynomial-time, polynomial-demand-query truthful-in-expectation mechanism with a universal constant welfare approximation for arbitrary subadditive bidders?
--
--   There are m distinct indivisible items M=[m] and n buyers. A valuation v:2^M→R_≥0 is normalized by v(∅)=0, monotone under set inclusion, and subadditive: v(S∪T)≤v(S)+v(T) for all S,T⊆M. A feasible allocation gives pairwise disjoint item subsets S_i to the buyers; unsold items are allowed. Welfare is ∑_i v_i(S_i), and OPT(v) is its maximum over feasible allocations. In this oracle variant all valuation values are nonnegative rationals of at most L bits each; the full valuation table is not supplied. For any subset S a value query returns v_i(S). For nonnegative rational item prices p, a demand query returns a bundle maximizing v_i(S)−∑_{j∈S}p_j, choosing the lexicographically least characteristic vector among maximizers. The answer includes the bundle’s value. Query inputs and all payments must have polynomial bit length in n+m+L. A reported type is any valuation in this same domain, and its oracle answers are those of that valuation; arbitrary inconsistent transcripts are not a separate strategy type.
--
--   The randomized mechanism outputs disjoint bundles X_i and rational payments P_i. For every true v_i, alternative reported valuation v_i′, and other reports v_−i, require E[v_i(X_i(v_i,v_−i))−P_i(v_i,v_−i)]≥E[v_i(X_i(v_i′,v_−i))−P_i(v_i′,v_−i)]. Also require nonnegative expected utility when reporting truthfully and no positive transfers (P_i≥0 for every outcome). Feasibility is required in every outcome. For every valuation profile, E[∑_i v_i(X_i)]≥α OPT(v) for one absolute α>0. Runtime, number of queries and output length are polynomial in n+m+L in the worst case over coins, excluding the oracle’s internal computation but including writing prices and reading answers. No prior distributions are provided.
--
--   Give a complete Lean-checked proof of the proposition or its negation for the stated model. The proposition has no complexity assumption. A hardness implication supplies a negative answer only together with a proof of its premise. Universal truthfulness is stronger than required; guarantees for only submodular valuations do not cover this domain.
-- source:
--   TCS-7507, Constant-factor truthful subadditive combinatorial auctions, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7507. Sepehr Assadi; Thomas Kesselheim; Sahil Singla Improved Truthful Mechanisms for Subadditive Combinatorial Auctions: Breaking the Logarithmic Barrier, Abstract; subadditive domain, computational and demand-query guarantees. https://arxiv.org/abs/2010.01420. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/AuctionsExtra.lean (TCS500.Full.D.Auction.truthfulSubadditive).

import Definitions.hex_be.hex_0b.Def_TCS500_D_Interaction

theorem TCS500.Atlas.TCS7507 :
    TCS500.Full.D.Auction.truthfulSubadditive := by sorry
