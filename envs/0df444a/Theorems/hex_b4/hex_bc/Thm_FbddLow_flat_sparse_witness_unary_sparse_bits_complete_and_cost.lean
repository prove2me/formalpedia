-- Prove2me | Theorems.hex_b4.hex_bc.Thm_FbddLow_flat_sparse_witness_unary_sparse_bits_complete_and_cost
-- name    : FbddLow.flat_sparse_witness_unary_sparse_bits_complete_and_cost
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-17T07:29:00.249487+00:00
-- url     : https://prove2.me/theorems/b4bcba65-e620-500e-9455-eadbfa0ddee1
-- title:
--   Minimum bounded-disagreement witnesses with a polynomial trace bound
-- statement:
--   Let $E$ and $F$ be valid array-encoded read-once Boolean branching programs on $n$ variables, and let $d$ be the natural number represented by a little-endian Boolean list. Let $K$ be the length of a second Boolean list; the values of that list's bits are ignored. Suppose the difference of $E$ and $F$ has at most $K$ nonzero algebraic-normal-form monomials of degree at most $d$.
--
--   The specified search, applied to their canonical flat encodings, successfully returns a result. It returns no witness exactly when $E$ and $F$ agree on every input of Hamming weight at most $d$. It returns a witness exactly when a disagreement of weight at most $d$ exists, and every returned witness has minimum Hamming weight among all disagreements.
--
--   If $T$ is the combined length of the two flat encodings, the threshold list, and the unary sparsity list, the explicitly defined trace counter $C$ satisfies
--
--   $$C\le 200(2T+1)^3+P(2T)+31(T+1)^2+4,$$
--
--   where $P$ is the fixed natural-coefficient polynomial `capAwareUnivariateCost` in the formal model. This is an abstract trace bound, not a proved simulation or running-time bound for a standard bit machine. In particular, the input length includes $K$ itself rather than $\log K$.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_68.hex_db.Def_FbddLow_UnarySparseBitsFlat
open FbddLow
open FbddLow.BinaryOps

theorem FbddLow.flat_sparse_witness_unary_sparse_bits_complete_and_cost {n s m : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m)
    (dBits sparseCells : List Bool)
    (hcard : (lowPart (SparseBDD.diff E.toDag F.toDag) (value dBits)).card ≤
      sparseCells.length) :
    let a := flattenDagBits (encodeDagBits E)
    let b := flattenDagBits (encodeDagBits F)
    let T := a.length + b.length + dBits.length + sparseCells.length
    (∃ result, (flatRawWitnessUnarySparseBitsTrace (n := n) (s := s) (m := m)
      a b dBits sparseCells).1 = some result) ∧
    ((flatRawWitnessUnarySparseBitsTrace (n := n) (s := s) (m := m)
      a b dBits sparseCells).1 = some none ↔
      ∀ x : SparseBDD.X n, weight x ≤ value dBits →
        SparseBDD.eval E.toDag x = SparseBDD.eval F.toDag x) ∧
    ((∃ w, (flatRawWitnessUnarySparseBitsTrace (n := n) (s := s) (m := m)
      a b dBits sparseCells).1 = some (some w)) ↔
      ∃ x : SparseBDD.X n, weight x ≤ value dBits ∧
        SparseBDD.eval E.toDag x ≠ SparseBDD.eval F.toDag x) ∧
    (∀ w, (flatRawWitnessUnarySparseBitsTrace (n := n) (s := s) (m := m)
      a b dBits sparseCells).1 = some (some w) →
      ∃ x : SparseBDD.X n, w = List.ofFn x ∧
        SparseBDD.eval E.toDag x ≠ SparseBDD.eval F.toDag x ∧
        weight x ≤ value dBits ∧
        ∀ y : SparseBDD.X n,
          SparseBDD.eval E.toDag y ≠ SparseBDD.eval F.toDag y →
            weight x ≤ weight y) ∧
    (flatRawWitnessUnarySparseBitsTrace (n := n) (s := s) (m := m)
      a b dBits sparseCells).2 ≤
      200 * (2 * T + 1) ^ 3 +
        Polynomial.eval (2 * T) BinaryStorage.capAwareUnivariateCost +
        31 * (T + 1) ^ 2 + 4 := by sorry
