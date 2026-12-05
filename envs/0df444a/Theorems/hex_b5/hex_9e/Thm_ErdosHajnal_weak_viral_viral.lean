-- Prove2me | Theorems.hex_b5.hex_9e.Thm_ErdosHajnal_weak_viral_viral
-- name    : ErdosHajnal.weak_viral_viral
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-12-05T11:37:46.797122+00:00
-- url     : https://prove2.me/theorems/b59eff0a-765a-56bc-bae4-653a9dc04d53
-- title:
--   Weak virality implies virality
-- statement:
--   **Weak virality implies virality.**
--
--   Let $H$ be a finite graph. If $H$ is **weakly viral** — there is an integer $d\ge 1$ such that for every $\varepsilon\in(0,\tfrac12)$, every finite graph $X$ with at most $(\varepsilon^d|X|)^{|H|}$ induced copies of $H$ has a vertex subset $S$ with $|S|\ge\varepsilon^d|X|$ on which $X[S]$ or its complement has at most $\varepsilon\binom{|S|}{2}$ edges — then $H$ is **viral**: there is an integer $D\ge 1$ such that for every $\varepsilon\in(0,\tfrac12)$, every finite graph $X$ with at most $(\varepsilon^D|X|)^{|H|}$ induced copies of $H$ has a vertex subset $S$ with $|S|\ge\varepsilon^D|X|$ such that the maximum degree of $X[S]$, or of its complement, is at most $\varepsilon|S|$.
--
--   This is Lemma 4.1 of Nguyen–Scott–Seymour, *Induced subgraph density. IV. New graphs with the Erdős–Hajnal property* (arXiv:2307.06455). It is the elementary passage from an average-degree bound to a maximum-degree bound: a graph on $t$ vertices with at most $\varepsilon\binom{t}{2}$ edges has fewer than $t/2$ vertices of degree more than $2\varepsilon t$, so deleting those vertices leaves a set of at least $t/2$ vertices of maximum degree at most $2\varepsilon t$. Enlarging the exponent absorbs the factor $2$ and the change of scale. Together with the Bucić–Fox–Pham equivalence between virality and the Erdős–Hajnal property, this lemma lets a structural argument work with the weaker average-degree conclusion.
--
--   **Formalization Note** `ErdosHajnal.WeakViral H` is weak virality and `ErdosHajnal.Viral H` is virality; both are defined in the imported platform definitions. The exponents are positive natural numbers.
-- source:
--   T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. IV. New graphs with the Erdős–Hajnal property, Transactions of the AMS (2026), arXiv:2307.06455, Section 4, Lemma 4.1 (a weak viral exponent is converted to a viral exponent by enlarging it).

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_93.hex_6d.Def_ErdosHajnal_Viral
import Definitions.hex_36.hex_9c.Def_ErdosHajnal_WeakViral

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem weak_viral_viral {W : Type} [Finite W] (H : SimpleGraph W) :
    WeakViral H → Viral H := by
  sorry

end ErdosHajnal
