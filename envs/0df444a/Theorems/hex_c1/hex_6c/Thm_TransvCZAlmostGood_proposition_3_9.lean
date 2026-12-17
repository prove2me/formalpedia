-- Prove2me | Theorems.hex_c1.hex_6c.Thm_TransvCZAlmostGood_proposition_3_9
-- name    : TransvCZAlmostGood.proposition_3_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:26.754579+00:00
-- url     : https://prove2.me/theorems/c16ce136-e691-50a1-a1f8-6827da000266
-- title:
--   Proposition 3.9 — the subdivision map is a chain map
-- statement:
--   Let $X$ be a finite regular cell complex (incidence numbers $0,\pm1$) and $\mathbb F_q$ a finite field of characteristic $2$. The subdivision map $S_\#:C_\bullet(X;\mathbb F_q)\to C_\bullet(\operatorname{sd}X;\mathbb F_q)$, $S_\#(\sigma)=\sum_{\sigma_0<\dots<\sigma_{k-1}<\sigma}[\sigma_0,\dots,\sigma_{k-1},\sigma]$, is a chain map:
--   $$\partial\,S_\#=S_\#\,\partial.$$
--
--   Differences from the source:
--   - generalization: finite regular cell complex (Definition 2.1) → regular cell poset `IsRegularCellPoset`: graded, even diamonds, two vertices per edge, closed cells F2-acyclic; reason: these are the properties of a regular CW face poset the paper uses (pp. 4, 12–14); every face poset of a finite regular cell complex satisfies them, so the Lean statement specializes to the source
--   - encoding: C_•(X; F_q) graded → scalar chains X → K (all degrees), S_# degree-preserving; reason: same chain complexes
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Proposition 3.9, eqs. (3.21)–(3.26), pp. 11–12

import Mathlib
import Definitions.hex_1e.hex_23.Def_TransvCZAlmostGood_Subdivision

namespace TransvCZAlmostGood

/-- Proposition 3.9: the subdivision map `S_#` is a chain map. -/
theorem proposition_3_9 {X : Type} [PartialOrder X] [Fintype X] [CellPoset X]
    (hX : IsRegularCellPoset X) (K : Type) [Field K] [Fintype K] [CharP K 2] :
    bdry K ∘ₗ subdivMap K X = subdivMap K X ∘ₗ bdry K := by sorry

end TransvCZAlmostGood
