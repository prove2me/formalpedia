-- Prove2me | Theorems.hex_69.hex_5a.Thm_MixedTomoReduction_theorem_4_2
-- name    : MixedTomoReduction.theorem_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:24.541201+00:00
-- url     : https://prove2.me/theorems/695a22a2-db52-5299-b817-d8430f5870c3
-- title:
--   Existence of efficient approximate unitary $t$-designs
-- statement:
--   Let $d=2^q$ be a power of two. There are a fixed finite set of unitary one- and two-qubit gates and a polynomial $p$ such that, for every $t$, there is a distribution $P$ over $U(d)$ with:
--
--   1. $P$ is a $\tfrac12$-approximate unitary $t$-design;
--   2. every unitary in $P$ is the unitary of a $q$-qubit circuit of at most $p(q\cdot t)$ gates from the gate set;
--   3. the circuit is computed from uniformly random bits by classical processing (a Boolean circuit) of size at most $p(q\cdot t)$: $P$ is the law of the generated circuit's unitary.
--
--   Designs of degree $t=6d+1$ make the [GKKT20] tomography algorithm gate-efficient (Theorem 1.2).
--
--   **Formalization Note** $U(d)$ is indexed by $q$-bit strings. The generated circuit has $L\le p(qt)$ slots, each a gate index and two wire indices in binary.
--
--   Differences from the source:
--   - reading: "a fixed discrete gate set" → a finite indexed family of unitary one- and two-qubit gates chosen before d and t; reason: the paper does not name the set; one- and two-qubit gates are the cost model of footnote 2
--   - reading: unitaries "constructed using a log₂(d)-qubit circuit that consists of poly(log₂(d)·t) gates" and "computing the circuit … takes poly(log₂(d)·t) classical processing" → P is the law of the unitary of the circuit, in a fixed binary slot format, output by a Boolean circuit of size ≤ p(q·t) on s uniformly random bits, with at most p(q·t) slots; reason: the paper fixes no description format for circuits or model of classical processing
--   - encoding: d a power of two → d = 2^q, U(d) indexed by q-bit strings; reason: same instances
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 24, Theorem 4.2

import Mathlib
import Definitions.hex_20.hex_db.Def_MixedTomoReduction_Circuits

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Theorem 4.2 (p. 24): efficient `1/2`-approximate unitary `t`-designs on `q = log₂ d` qubits.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem theorem_4_2 :
    ∃ (g : ℕ) (S : Fin g → QAlgorithms.Gate),
      (∀ k, (S k).IsUnitary ∧ ((S k).arity = 1 ∨ (S k).arity = 2)) ∧
      ∃ p : Polynomial ℕ, ∀ q t : ℕ,
        ∃ P : Measure (Matrix.unitaryGroup (QAlgorithms.Qubits q) ℂ),
          IsApproxDesign (1 / 2) t P ∧
          ∃ (L s : ℕ) (G : QAlgorithms.BoolCircuit s (L * slotBits g q)),
            G.WellFormed ∧ L ≤ p.eval (q * t) ∧ G.size ≤ p.eval (q * t) ∧
            P.map (fun V : Matrix.unitaryGroup (QAlgorithms.Qubits q) ℂ => (V : Op (QAlgorithms.Qubits q))) =
              (uniformBits s).map (fun x => generatedUnitary S q L (G.eval x)) := by sorry

end MixedTomoReduction
