-- Prove2me | Theorems.hex_b5.hex_d9.Thm_TuzaBelowEightThirds_TuzaEndToEnd_shortcut_altWalk
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.shortcut_altWalk
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:28.353501+00:00
-- url     : https://prove2.me/theorems/b5d98ec1-364d-5b24-b0b6-38e28d6fd4fc
-- title:
--   Cycle Shortcutting for Bipartite Alternating Walks
-- statement:
--   Let $\alpha$ and $\beta$ be types (with decidable equality on $\alpha$), let $R : \alpha \to \beta \to \mathrm{Prop}$ be a bipartite relation, and let $M \subseteq \alpha \times \beta$ be a finite set of matched pairs. Suppose $(a, b)$ is an $M$-alternating walk of length $n$ (`IsAltWalk R M n a b`) with left sequence $a : \mathrm{Fin}(n+1) \to \alpha$ and right sequence $b : \mathrm{Fin}\,n \to \beta$, and suppose the left sequence repeats a vertex at indices $i < j$ ($a_i = a_j$). Then there exists a strictly shorter $M$-alternating walk $(a', b')$ of length $m < n$ reaching the same final left vertex:
--
--   $$\exists m < n,\ a' : \mathrm{Fin}(m+1) \to \alpha,\ b' : \mathrm{Fin}\,m \to \beta,\qquad \mathrm{IsAltWalk}(R, M, m, a', b') \ \wedge\ a'_m = a_n.$$
--
--   This shortcutting lemma ensures that a minimum-length augmenting alternating walk in the proof of König's bipartite theorem (`konig_bipartite`) never repeats a left vertex, enabling a clean symmetric-difference augmentation.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix A.2 / TuzaCore.lean

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {α β : Type*}

theorem TuzaBelowEightThirds.TuzaEndToEnd.shortcut_altWalk [DecidableEq α] {R : α → β → Prop} {M : Finset (α × β)}
    {n : ℕ} {a : Fin (n + 1) → α} {b : Fin n → β}
    (hw : IsAltWalk R M n a b) {i j : Fin (n + 1)} (hij : i < j) (heq : a i = a j) :
    ∃ (m : ℕ) (a' : Fin (m + 1) → α) (b' : Fin m → β),
      m < n ∧ IsAltWalk R M m a' b' ∧ a' (Fin.last m) = a (Fin.last n) := by sorry
