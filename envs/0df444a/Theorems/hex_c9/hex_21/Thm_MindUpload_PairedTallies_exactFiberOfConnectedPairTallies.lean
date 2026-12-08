-- Prove2me | Theorems.hex_c9.hex_21.Thm_MindUpload_PairedTallies_exactFiberOfConnectedPairTallies
-- name    : MindUpload.PairedTallies.exactFiberOfConnectedPairTallies
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-07T22:33:52.272769+00:00
-- url     : https://prove2.me/theorems/c9210114-6452-53ba-b41b-9cea4e2f17ec
-- title:
--   Exact recovery of binary replication outcomes from overlapping pair tallies
-- statement:
--   Suppose each condition in a fixed replication suite has a binary outcome: one if it met the prespecified criterion and zero otherwise. An old report preserves only the number of passes in each tested pair of conditions, not which condition passed. The same condition has the same outcome in every recorded pair. Let $V$ be the nonempty set of conditions and let $E$ be the undirected connected graph of reported pairs. Write $f:V\to\{0,1\}$ for the actual outcomes.
--
--   Determine all assignments $g:V\to\{0,1\}$ that give the same tally as $f$ on every reported pair. Prove that $g=f$ always works and that the only possible distinct assignment is the global complement $g=1-f$, which works exactly when every reported pair contains one pass and one fail. Equivalently, for every $g$,
--   $$
--     (\forall\{u,v\}\in E,\ g(u)+g(v)=f(u)+f(v))
--     \quad\Longleftrightarrow\quad
--     g=f\ \lor\ \bigl(g=1-f\ \land\ \forall\{u,v\}\in E,\ f(u)\ne f(v)\bigr).
--   $$
--
--   For instance, if both edges of a three-condition path report one pass, the path admits exactly two outcome assignments. A tally of zero or two on even one reported edge rules out the complement. Any connected pair design with an odd cycle therefore determines all exact binary outcomes. This is an identifiability test for a record of exact pair totals, not a claim that the underlying benchmarks were reproduced, that outcomes are statistically independent, or that noisy reports can be inverted. The Lean statement uses a relation with reachability between every pair of vertices; an undirected graph is represented by its symmetric edge relation.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Basic

namespace MindUpload.PairedTallies

def tally (a b : Bool) : ℕ :=
  (if a then 1 else 0) + (if b then 1 else 0)

theorem exactFiberOfConnectedPairTallies
    {V : Type*} (edge : V → V → Prop)
    (connected : ∀ u v, Relation.ReflTransGen edge u v)
    (f g : V → Bool) :
    (∀ u v, edge u v → tally (g u) (g v) = tally (f u) (f v)) ↔
      g = f ∨ (g = (fun v => !(f v)) ∧ ∀ u v, edge u v → f u ≠ f v) := by sorry

end MindUpload.PairedTallies
