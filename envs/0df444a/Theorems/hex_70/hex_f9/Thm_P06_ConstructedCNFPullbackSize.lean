-- Prove2me | Theorems.hex_70.hex_f9.Thm_P06_ConstructedCNFPullbackSize
-- name    : P06_ConstructedCNFPullbackSize
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T07:11:01.527683+00:00
-- url     : https://prove2.me/theorems/70f96c69-18d3-5e74-be8d-a69711cfc9e9
-- title:
--   Bounded-width CNF pullback preserves both IPS identities with explicit atomic DAG and degree bounds
-- statement:
--   Over F₂, take n original variables, m auxiliary variables, c old clauses and q extended slots. Each auxiliary is an XOR of at most s signed products with distinct underlying variables per product. Assume the old clauses and the ordinary projections of definition and replacement clauses have no repeated variable, the auxiliary width of each such new clause is at most w, and after auxiliary specialization each definition vanishes and each replacement agrees with its designated old clause on the Boolean cube. Given a shared extended arithmetic DAG of degree at most D that evaluates to zero with slots cleared and one with the extended generators filled, the explicitly compiled pullback satisfies both identities as ordinary polynomials for the original Boolean and clause generators. Its degree is at most D·max(1,(w+1)n,2n). Its node count is at most the source node count plus (n+m+q)·G, where G = 4+s(2+4n)+(s²+s)(2+nT(2n))+(s+1)^w(2+nT((w+1)n)) and T(L)=10+10L+16L²+6n. The compiler uses atomic variable and constant leaves and shares the input replacements across all source uses.
-- source:
--   P06 CNF re-encoding result P06CNFPullback.constructed_cnf_pullback_size, from PullbackSize.lean and its local declaration dependencies. The proof concerns this bounded-width pullback only.

import Definitions.hex_a4.hex_95.Def_P06CNFPullbackAtomic
open P06CNFPullback P06TwoTreeCircuit MvPolynomial

theorem P06_ConstructedCNFPullbackSize {n m c q s w : ℕ} (Q : AuxiliaryExpressionData n m s)
    (old : Fin c → List (Literal n)) (slot : Fin q → LocalSlot n m c)
    (hvalid : ValidLocalSlots Q old w slot) (source : FiniteDAG (ExtendedSource n m q) K) (D : ℕ)
    (hdegree : (source.eval C X).totalDegree ≤ D)
    (hzero : aeval extendedZeroMap (source.eval C X) = 0)
    (hfilled : aeval (extendedFilledMap (fun j => extendedSlotGenerator (slot j)))
      (source.eval C X) = 1) :
    let result := (constructedPullbackDAG Q slot source).eval C X
    aeval originalZeroMap result = 0 ∧
    aeval (originalFilledMap (cnfOriginalGenerators old)) result = 1 ∧
    result.totalDegree ≤ D * cnfPullbackDegreeFactor n w ∧
    (constructedPullbackDAG Q slot source).size ≤
      source.size + (n + m + q) * pullbackInputGateBudget n s w := by sorry
