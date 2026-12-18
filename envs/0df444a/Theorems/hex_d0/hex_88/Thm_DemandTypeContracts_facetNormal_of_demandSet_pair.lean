-- Prove2me | Theorems.hex_d0.hex_88.Thm_DemandTypeContracts_facetNormal_of_demandSet_pair
-- name    : DemandTypeContracts.facetNormal_of_demandSet_pair
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:06:29.55021+00:00
-- url     : https://prove2.me/theorems/d08897f3-1731-55f0-bb9f-3f5dbc7eb108
-- title:
--   Two demanded bundles give a facet normal (Lemma D.2, $\Leftarrow$)
-- statement:
--   Let $f : 2^{[n]} \to \mathbb R$ be any set function and let $p \in \mathbb R^n$ be a price vector. Write
--   $$u_p(S) = f(S) - \sum_{i \in S} p_i$$
--   for the buyer's utility of a bundle $S \subseteq [n]$, and $D_f(p)$ for the set of utility-maximizing bundles. Suppose that exactly two distinct bundles are demanded at $p$:
--   $$D_f(p) = \{S, T\}, \qquad S \neq T.$$
--   Then the ternary vector $\chi_S - \chi_T \in \{-1,0,1\}^n$ is a facet normal of $f$: it is nonzero, and there is $\varepsilon > 0$ such that for every price vector $q$ with $\|q - p\|_\infty < \varepsilon$,
--   $$q \text{ lies in the locus of indifference prices of } f \iff (q - p)\cdot(\chi_S - \chi_T) = 0 .$$
--   In words, near $p$ the locus of indifference prices is exactly the hyperplane through $p$ orthogonal to $\chi_S - \chi_T$.
--
--   This is the "if" direction of Lemma D.2 of the source. It is the basic tool for exhibiting facet normals: to show that a vector lies in $V(f)$ it suffices to find a price at which exactly two bundles with that indicator difference are demanded.
--
--   **Formalization Note** The locus is the set of prices with at least two demanded bundles, and facet normals are defined geometrically (`IsFacetNormal`), independently of this characterization.
-- source:
--   Baldwin, Dütting, Feldman, Schlesinger, Combinatorial Contracts Through Demand Types, arXiv:2604.15125v1, p. 28, Lemma D.2 (the direction from D_f(p) = {S, T} to a facet normal)

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- Lemma D.2 of arXiv:2604.15125v1 (p. 28), the direction from two demanded bundles to a
facet normal: if exactly two distinct bundles are demanded at some price vector, their
indicator difference is a facet normal. -/
theorem facetNormal_of_demandSet_pair :
    ∀ {n : ℕ} (f : Valuation n) (p : Price n) (S T : Bundle n), S ≠ T →
      demandSet f p = {S, T} →
        (fun i => indicator S i - indicator T i : SignedVector n) ∈ facetNormals f := by sorry

end DemandTypeContracts
