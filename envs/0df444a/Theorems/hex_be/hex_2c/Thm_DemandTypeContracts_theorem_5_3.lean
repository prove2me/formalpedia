-- Prove2me | Theorems.hex_be.hex_2c.Thm_DemandTypeContracts_theorem_5_3
-- name    : DemandTypeContracts.theorem_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:32.390142+00:00
-- url     : https://prove2.me/theorems/be2c5e21-190f-5850-8689-13039f070549
-- title:
--   Theorem 5.3 — correctness and cost of Algorithm 1
-- statement:
--   (1) For every positive n, demand cover V, function f in its demand type and real price vector, every run of Algorithm 1 (with any resolution of the argmax ties in line 6) returns a demanded bundle. (2) Algorithm 1 is implemented by one uniform program of the unit-cost real-RAM with a value oracle which, given V as a list, the prices and the oracle, halts within a polynomial in n and |V| number of steps with the output of a run of Algorithm 1.
--
--   Differences from the source:
--   - encoding: Algorithm 1 runs in polynomial time in |V_n| and n → a uniform real-RAM program whose output is that of a run of Algorithm 1 halts within a(n+1)^d(|V|+1)^d steps on the cover given as a duplicate-free list; reason: the paper leaves the machine model implicit; the cover must be presented to the algorithm as data
-- source:
--   arXiv:2604.15125v1, Theorem 5.3, p. 20

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Theorem 5.3, p. 20. (1) Every run of Algorithm 1, for every
resolution of the argmax ties, outputs a demanded bundle. (2) Algorithm 1 has an implementation
as one uniform program of the unit-cost real-RAM with a value oracle that, given the cover as a
list, the prices and the oracle, halts within a polynomial in `n` and `|V_n|` number of steps
with the output of a run of Algorithm 1 in register `N 0`. -/
theorem theorem_5_3 :
    (∀ {n : ℕ}, 0 < n → ∀ (V : Cover n), IsDemandCover V →
      ∀ (f : Valuation n), f ∈ demandType V → ∀ (p : Price n),
        ∀ R : AlgorithmOneRun V f p, IsDemanded f p R.output) ∧
    ∃ (P : Program) (a d : ℕ), ∀ n, 0 < n → ∀ (V : Cover n), IsDemandCover V →
      ∀ (L : List (SignedVector n)), L.Nodup → {v | v ∈ L} = V →
        ∀ (f : Valuation n), f ∈ demandType V → ∀ (p : Price n),
          let s := P.after (⟨f, List.ofFn p, encodeCover L⟩ : OracleInput n)
            (a * ((n + 1) * (L.length + 1)) ^ d)
          P.IsHalted s ∧ ∃ R : AlgorithmOneRun V f p, R.output = bundleOfMask n (s.natReg 0) := by sorry

end DemandTypeContracts
