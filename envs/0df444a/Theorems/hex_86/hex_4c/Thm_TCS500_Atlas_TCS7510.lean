-- Prove2me | Theorems.hex_86.hex_4c.Thm_TCS500_Atlas_TCS7510
-- name    : TCS500.Atlas.TCS7510
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:30.373404+00:00
-- url     : https://prove2.me/theorems/864c83b6-3be1-5f6c-8fd8-31d3aa1ad2f7
-- title:
--   Black-box conversion to dominant-strategy truthfulness without expected-welfare loss (TCS-7510)
-- statement:
--   For the finite rational single-parameter model below, is there a polynomial-query black-box transformation to dominant-strategy truthfulness in expectation that loses no expected welfare?
--
--   There are n agents. Agent i has a finite publicly listed support V_i⊆Q_≥0 with publicly listed positive rational probabilities F_i summing to one; values are independent. All supports and probabilities have total bit length L. Reports are restricted to these supports. A deterministic oracle A accepts any profile in ∏_i V_i and returns an allocation x∈[0,1]^n∩Q^n with each coordinate encoded in at most B bits, where B is supplied. There is an arbitrary unknown feasible set X⊆[0,1]^n containing every oracle output; no downward closure, membership oracle or explicit description is supplied.
--
--   A simulator on an actual reported profile may make adaptive queries to A at other profiles and must output one allocation returned by one of its queries, with no permutation or coordinate modification unless that modified vector is itself an observed output. It also returns rational payments. It may sample from the listed priors with fresh private coins, but has no stored exponential advice or free preprocessing. All work, queried input lengths and payment output lengths have expected polynomial cost in n+L+B, on every profile, and the expected number of oracle queries is polynomial in those parameters. Oracle evaluation itself is charged one call plus reading its answer.
--
--   For every i, v_i,v_i′∈V_i and v_−i∈∏_{j≠i}V_j, require E[v_i x_i(v_i,v_−i)−p_i(v_i,v_−i)]≥E[v_i x_i(v_i′,v_−i)−p_i(v_i′,v_−i)], with expectations over simulator randomness only. Payments must be integrable; no individual-rationality or no-subsidy requirement is imposed in this variant. Require E_{v∼∏F_i,coins}[∑_i v_i x_i(v)]≥E_{v∼∏F_i}[∑_i v_i A_i(v)] exactly, without ε loss. One uniform transformation must work for every such prior and oracle.
--
--   Give a complete Lean-checked proof of the proposition or its negation for the stated model. Bayesian truthfulness, preservation only up to an additive loss, or impossibility only for MIDR transformations does not settle this stated variant.
-- source:
--   TCS-7510, Black-box conversion to dominant-strategy truthfulness without expected-welfare loss, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7510. Brendan Lucier Black-Box Reductions to DSIC Mechanism Design, Problem Description, Gap and Research Goal; file blob 5216c368ccf42d562f8cfbc31a500e8ecd9bad7d. https://github.com/aieconcs/econcs-bench/blob/main/black-box-dsic-mechanism-design/PROBLEM.md. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/AuctionsExtra.lean (TCS500.Full.D.Auction.blackBoxTruth).

import Definitions.hex_be.hex_0b.Def_TCS500_D_Interaction

theorem TCS500.Atlas.TCS7510 :
    TCS500.Full.D.Auction.blackBoxTruth := by sorry
