-- Prove2me | Theorems.hex_6c.hex_20.Thm_ThreeSumFuture_sparse_batch_interpolation_rank_lower_bound
-- name    : ThreeSumFuture.sparse_batch_interpolation_rank_lower_bound
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:02:13.522118+00:00
-- url     : https://prove2.me/theorems/6c203b1e-3a4c-5e33-b003-c973678648a4
-- title:
--   A rank lower bound for interpolation on adversarial sparse batches
-- statement:
--   Let $Q$ and $P$ be finite sets of exponent vectors. Each query is incident to at least $d$ predecessors and each predecessor to at most $D$ queries. Every incident predecessor is coordinatewise at most its query. Suppose
--   $$|P|\binom D t\binom{|Q|-t}{m-t}<\binom{|Q|}{m}.$$
--   There is then an $m$-query batch such that any family of evaluation stencils correctly extracting its coefficients on polynomials of the appropriate total degrees must satisfy
--   $$m d\leq t\left|\bigcup_{q\in\text{batch}}S_q\right|.$$
--
--   The evaluation points, supports, and coefficients can be chosen after observing the batch. The bound concerns exact coefficient extraction of the specified polynomial spaces.
-- source:
--   Original composition of the finite batch obstruction and the coefficient-stencil rank lemma for the 3SUM frontier. Algorithmic context: Timothy M. Chan, https://arxiv.org/abs/2610.42012, Sections 2.1 and 3.1

import Theorems.hex_fc.hex_31.Thm_ThreeSumFuture_adaptive_cache_batch_obstruction
import Theorems.hex_c9.hex_1d.Thm_ThreeSumFuture_interpolation_stencil_downset_rank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

set_option maxHeartbeats 1500000

theorem ThreeSumFuture.sparse_batch_interpolation_rank_lower_bound {I E K : Type} [Fintype I] [DecidableEq I] [DecidableEq E] [Field K]
    (queries predecessors : Finset (I → ℕ))
    (neighbors : predecessors → Finset queries)
    (hbelow : ∀ p : predecessors, ∀ q ∈ neighbors p, ∀ i, p.val i ≤ q.val i)
    (m t d D : ℕ)
    (hdegUpper : ∀ p : predecessors, (neighbors p).card ≤ D)
    (hdegLower : ∀ q : queries, d ≤ (Finset.univ.filter fun p : predecessors => q ∈ neighbors p).card)
    (hChoose : predecessors.card * (D.choose t * (queries.card - t).choose (m - t)) <
      queries.card.choose m) :
    ∃ batch : Finset queries, batch.card = m ∧
      ∀ (point : E → I → K) (stencil : (I → ℕ) → Finset E) (coeff : (I → ℕ) → E → K),
        (∀ q ∈ batch, ∀ a : I → ℕ, (∑ i, a i) ≤ ∑ i, q.val i →
          (∑ e ∈ stencil q.val, coeff q.val e * ∏ i, point e i ^ a i) =
            if a = q.val then 1 else 0) →
        m * d ≤ (batch.biUnion fun q => stencil q.val).card * t := by sorry
