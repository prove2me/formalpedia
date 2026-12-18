-- Prove2me | Theorems.hex_9a.hex_a4.Thm_IdentifyControl_remark_3_7
-- name    : IdentifyControl.remark_3_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:46:31.310512+00:00
-- url     : https://prove2.me/theorems/9aa4da42-dcd4-54db-b858-5d77d9e9ab3b
-- title:
--   Remark 3.7: identifying sets for set systems via symmetric differences
-- statement:
--   Let $E$ be a finite ground set and let $\mathcal F$ be a family of subsets of $E$. Write $X = \{\chi_F : F \in \mathcal F\} \subseteq \{0,1\}^E$ for the set of incidence vectors of its members, so that $\mathcal F = \mathcal F(X)$. Then a set $S \subseteq E$ is identifying for $X$ if and only if
--
--   $$
--   (F \,\Delta\, F') \cap S \neq \emptyset \qquad \text{for all } F, F' \in \mathcal F \text{ with } F \neq F' .
--   $$
--
--   This is the set-system view of identifying sets in the binary setting. Two incidence vectors differ exactly on the symmetric difference of the two sets, so $S$ separates them iff it meets that difference. This view underlies the path and set-cover reductions of Sections 4 and 6.
--
--   **Formalization Note** Subsets of $E$ are `Finset E` (any type $E$ with decidable equality), and $\chi_F$ is `Digraph.indicator F`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Remark 3.7, p. 7 (PDF 8)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph

set_option autoImplicit false

namespace IdentifyControl

theorem remark_3_7 {E : Type} [DecidableEq E] (𝓕 : Set (Finset E)) (S : Finset E) :
    IsIdentifying {x | ∃ F ∈ 𝓕, x = Digraph.indicator F} S ↔
      ∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, F ≠ F' → (symmDiff F F' ∩ S).Nonempty := by sorry

end IdentifyControl
