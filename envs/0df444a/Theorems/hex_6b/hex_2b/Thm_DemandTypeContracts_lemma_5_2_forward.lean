-- Prove2me | Theorems.hex_6b.hex_2b.Thm_DemandTypeContracts_lemma_5_2_forward
-- name    : DemandTypeContracts.lemma_5_2_forward
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:23:18.166192+00:00
-- url     : https://prove2.me/theorems/6b2b5cf6-ed2b-5a36-a7cc-2195a8e1eb74
-- title:
--   One-coordinate price changes keep an adjacent bundle demanded (Lemma 5.2, $\Rightarrow$)
-- statement:
--   Let $V \subseteq \{-1,0,1\}^n$ be a set of ternary vectors and let $f : 2^{[n]} \to \mathbb R_{\ge 0}$ belong to the demand type $\mathrm{Ctype}(V)$, i.e. every facet normal of $f$ lies in $V$. For a bundle $S \subseteq [n]$ let
--   $$A_V(S) = \{S\} \cup \{T \subseteq [n] : \chi_T - \chi_S \in V\}$$
--   be its set of adjacent bundles. If $p, q \in \mathbb R^n$ differ in at most one coordinate and $S \in D_f(p)$, then there exists
--   $$T \in D_f(q) \cap A_V(S).$$
--
--   This is the "only if" direction of Lemma 5.2 of the source, the key step in the correctness proof of the demand-query algorithm (Algorithm 1): moving the price vector parallel to a coordinate axis, a demanded bundle can always be updated to an adjacent one.
--
--   **Formalization Note** The prices are arbitrary real vectors and the demand type is defined via the geometric facet normals `facetNormals f`.
-- source:
--   Baldwin, Dütting, Feldman, Schlesinger, Combinatorial Contracts Through Demand Types, arXiv:2604.15125v1, p. 19, Lemma 5.2 (direction f ∈ Ctype(V_n) ⇒ adjacency property)

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma 5.2 (p. 19), the direction used by Algorithm 1: for `f` in the
demand type of `V`, after changing one price coordinate some demanded bundle is adjacent to a
previously demanded bundle. -/
theorem lemma_5_2_forward :
    ∀ {n : ℕ} (V : Cover n) (f : Valuation n), f ∈ demandType V →
      ∀ p q : Price n, DifferInAtMostOneCoordinate p q →
        ∀ S, IsDemanded f p S → ∃ T, IsDemanded f q T ∧ T ∈ adjacentBundles V S := by sorry

end DemandTypeContracts
