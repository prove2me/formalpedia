-- Prove2me | Theorems.hex_cb.hex_17.Thm_MixedEFM_PolyAlg_extend_perm
-- name    : MixedEFM.PolyAlg.extend_perm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:28:27.26506+00:00
-- url     : https://prove2.me/theorems/cb1761c6-7b10-5b09-b7bd-22acb947dc5a
-- title:
--   Extending a partial injection to a permutation with a class constraint
-- statement:
--   **Extending a partial injection to a permutation, respecting one class of free positions.**
--
--   Let $[N]=\{0,\dots,N-1\}$ and let $f$ be a partial map from $[N]$ to $[N]$ that is injective on its domain $\mathrm{dom}(f)$. Call a row $i$ *free* if $i\notin\mathrm{dom}(f)$, and a column $j$ *free* if $j\notin f(\mathrm{dom} f)$. Let $A$ be a set of rows and $B$ a set of columns, and suppose
--   $$\#\{\, i \text{ free} : i\in A \,\} \;=\; \#\{\, j \text{ free} : j\in B \,\}.$$
--   Then there is a permutation $\tau$ of $[N]$ that extends $f$, so $\tau(i)=f(i)$ for $i\in\mathrm{dom}(f)$, and that sends every free row $i$ to a free column with
--   $$i\in A \iff \tau(i)\in B.$$
--
--   This is the combinatorial device used to encode a feasible solution of a structured assignment problem as a permutation of a square assignment matrix. One prescribes the rows whose column is forced, and the remaining rows are completed class by class.
--
--   **Formalization Note** The partial map is `f : Fin N → Option (Fin N)` and the classes are decidable predicates `A`, `B`. Equality of the free-row and free-column counts outside the classes is not assumed: it follows from injectivity.
-- source:
--   Standard combinatorial fact (Hall-free completion by cardinality). Auxiliary lemma for the polynomial-time algorithm of Theorem 4.2 in arXiv:2511.04891v2 (Aziz, Lu, Mackenzie, Suzuki), Section 4, p. 12.

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic

open Finset

namespace MixedEFM.PolyAlg

theorem extend_perm {N : ℕ} (f : Fin N → Option (Fin N))
    (hinj : ∀ i j k, f i = some k → f j = some k → i = j)
    (A B : Fin N → Prop) [DecidablePred A] [DecidablePred B]
    (hcard : (univ.filter fun i => f i = none ∧ A i).card =
      (univ.filter fun j => (∀ i, f i ≠ some j) ∧ B j).card) :
    ∃ τ : Equiv.Perm (Fin N), (∀ i k, f i = some k → τ i = k) ∧
      ∀ i, f i = none → (A i ↔ B (τ i)) := by sorry

end MixedEFM.PolyAlg
