-- Prove2me | Theorems.hex_c4.hex_17.Thm_WeilConjectures_Etale_Embed_exists_finset_of_local
-- name    : WeilConjectures.Etale.Embed.exists_finset_of_local
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:11.36777+00:00
-- url     : https://prove2.me/theorems/c4170c0a-25f6-5f25-b5b5-46f93e008284
-- title:
--   A property holding near every point of a noetherian spectrum is covered by finitely many indices
-- statement:
--   Let $A$ be a noetherian ring and $P_i$ ($i\in\iota$) properties of points of $\operatorname{Spec}A$. If every point $x$ has an index $i$ and $f\notin x$ such that $P_i(y)$ holds for every prime $y\supseteq x$ with $f\notin y$, then finitely many indices cover $\operatorname{Spec}A$: there is a finite $s\subseteq\iota$ with every $y$ satisfying some $P_i$, $i\in s$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

variable {A : Type*} [CommRing A] [IsNoetherianRing A] {ι : Type*}

theorem WeilConjectures.Etale.Embed.exists_finset_of_local (P : ι → PrimeSpectrum A → Prop)
    (h : ∀ x : PrimeSpectrum A, ∃ i, ∃ f : A, f ∉ x.asIdeal ∧
      ∀ y : PrimeSpectrum A, x.asIdeal ≤ y.asIdeal → f ∉ y.asIdeal → P i y) :
    ∃ s : Finset ι, ∀ y : PrimeSpectrum A, ∃ i ∈ s, P i y := by sorry
