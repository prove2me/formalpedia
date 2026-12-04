-- Prove2me | Theorems.hex_ae.hex_43.Thm_LefebvreLemmas_alg_normal_inf_commutator_bot_central
-- name    : LefebvreLemmas.alg_normal_inf_commutator_bot_central
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:27.906066+00:00
-- url     : https://prove2.me/theorems/ae43512a-a8fc-5b90-9f84-2de407f9bdd7
-- title:
--   Normal inf commutator bot central
-- statement:
--   Let $H$ be a normal subgroup of a group $G$ with $H \cap [G,G] = 1$. Then $H$ is contained in the centre
--   $Z(G)$. (For $h \in H$, $g \in G$, the commutator $hgh^{-1}g^{-1}$ lies in $H \cap [G,G]$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard group-theory exercise).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_normal_inf_commutator_bot_central {G : Type*} [Group G] (H : Subgroup G) [hN : H.Normal] (hH : H ⊓ commutator G = ⊥) :
    H ≤ Subgroup.center G := by sorry
end LefebvreLemmas
