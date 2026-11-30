-- Prove2me | Theorems.hex_d6.hex_ab.Thm_KColoringFaster_ListBootstrap_bootstrap_core
-- name    : KColoringFaster.ListBootstrap.bootstrap_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:34:24.513171+00:00
-- url     : https://prove2.me/theorems/d6ab154d-88d6-47c1-871d-e3967da9ac6f
-- title:
--   Core of the general bootstrap (Theorem 5.1) from its three black boxes
-- statement:
--   This is the argument of Theorem 5.1 (the list-to-list bootstrap) with its three black boxes made explicit as hypotheses.
--
--   Fix an integer $k\ge 3$ and the constants of the seed-shortening lemma: $\beta_0>0$, an integer $\Delta_1$, a base $1\le C_S<2$ and a rate $c_S>0$. Assume:
--
--   1. **(Bounded-degree solver, Theorem 3.5.)** For all $0<\alpha\le 1$ and $\Delta>0$ there is $C<2$ such that $k$-list-coloring on $(\alpha,\Delta)$-bounded graphs is decided in $O^*(C^n)$ time with one-sided error at most $e^{-n}$.
--   2. **(Two-block solver, Corollary 3.8.)** One program decides list colorability of a pair $(I,Q)$ in $O^*\big(2^{n-|A_Q|}+2^{n-|B_R|}\big)$ time with one-sided error at most $e^{-n}$, where $A_Q=\{v: L(v)\subseteq Q\}$ and $B_R=\{v: L(v)\cap Q=\varnothing\}$.
--
--   Then there is $\varepsilon>0$ such that, whenever
--
--   3. **(Seed solver, Lemma 4.1.)** some program runs on every $k$-list-coloring instance in $O^*(C_S^n)$ time on every coin string and, relative to every list coloring $w$ with at most $\beta_0 n$ bad active vertices, outputs a list coloring with probability at least $1-e^{-c_S n}$,
--
--   the $k$-list-coloring problem over arbitrary palettes is decided by a randomized algorithm running in
--   $$O^*\big((2-\varepsilon)^n\big)$$
--   time on every coin string, which accepts every colorable instance with probability at least $1-e^{-n}$ and never accepts a non-colorable one.
--
--   The algorithm is the paper's list-to-list bootstrap: a seed call, a constellation of vertex-disjoint stars with a low-degree exit, a biased random palette split, random selections of $\ell$ stars whose leaves are restricted to $Q$, and a two-block call on each selection, all repeated a polynomial number of times.
--
--   **Formalization Note** Algorithms are programs of the integer RAM `CongruencyTU`, with running times in the `RandDecides`/`RandDecidesBy` sense of the mission's `Algorithms` definitions. The seed hypothesis is stated with $1\le C_S$; the case $C_S<1$ of Lemma 4.1 reduces to it.
-- source:
--   Zamir et al., arXiv:2607.25973 (k-Coloring is Faster than Computing the Chromatic Number), Section 5.2, proof of Theorem 5.1 (General bootstrap), pp. 22-24, and Algorithm 2

import Mathlib
import Definitions.hex_7a.hex_ab.Def_KColoringFaster_ListBootstrap_Instances
import Definitions.hex_09.hex_4c.Def_KColoringFaster_ListBootstrap_Algorithms
import Definitions.hex_62.hex_4f.Def_KColoringFaster_ListBootstrap_TwoBlock

open Classical

namespace KColoringFaster.ListBootstrap

open CongruencyTU

theorem bootstrap_core (k : ℕ) (hk : 3 ≤ k) (β₀ : ℝ) (hβ₀ : 0 < β₀) (Δ₁ : ℕ) (CS : ℝ)
    (hCS1 : 1 ≤ CS) (hCS : CS < 2) (cS : ℝ) (hcS : 0 < cS)
    (hLD : ∀ α Δ : ℝ, 0 < α → α ≤ 1 → 0 < Δ → ∃ C : ℝ, C < 2 ∧
      RandDecides encList ListInstance.n (fun I => MaxListLE k I ∧ IsBoundedGraph α Δ I.G)
        ListColorable (fun I => C ^ I.n) (expErr 1) zeroErr)
    (hTB : ∃ (P : Program) (p q : Polynomial ℕ),
      RandDecidesBy P p q encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I)
        (fun J => (2 : ℝ) ^ (J.I.n - J.supportedQ.card) + (2 : ℝ) ^ (J.I.n - J.supportedR.card))
        (expErr 1) zeroErr) :
    ∃ ε : ℝ, 0 < ε ∧
      ((∃ (P : Program) (p q : Polynomial ℕ), ∀ I : ListInstance, MaxListLE k I →
          AllRunsBounded P q (encList I) (budget p (encList I) (CS ^ I.n)) ∧
          ∀ w : Fin I.n → ℕ, IsListColoring I w → (badCount k Δ₁ I w : ℝ) ≤ β₀ * I.n →
            1 - expErr cS I.n ≤
              coinFrac P (encList I) (budget p (encList I) (CS ^ I.n)) (IsColoringOutput I)) →
        RandDecides encList ListInstance.n (MaxListLE k) ListColorable
          (fun I => (2 - ε) ^ I.n) (expErr 1) zeroErr) := by sorry

end KColoringFaster.ListBootstrap
