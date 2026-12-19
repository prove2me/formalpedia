-- Prove2me | Theorems.hex_68.hex_6a.Thm_RunIntersect_Tight_ri_components_ge
-- name    : RunIntersect.Tight.ri_components_ge
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-19T09:12:14.198171+00:00
-- url     : https://prove2.me/theorems/686a3dad-f086-521b-8646-6825c9309f5a
-- title:
--   Component count lower bound for a running intersection ordering
-- statement:
--   If nonempty subsets A_0..A_{m-1} of W have a running intersection ordering, then the hypergraph (W,{A_i}) has at least c+|W minus union| connected components, where c is the number of i with A_i disjoint from earlier sets (isolated nodes count as components).
-- source:
--   child lemma of RunIntersect.Tight.proposition_1

import Mathlib
import Definitions.hex_6f.hex_83.Def_RunIntersect_Tight_Setting
set_option autoImplicit false
open RunIntersect.Tight

theorem RunIntersect.Tight.ri_components_ge {α : Type*} [DecidableEq α] (W : Finset α)
    (l : List (Finset α)) (hsub : ∀ A ∈ l, A ⊆ W) (hne : ∀ A ∈ l, A.Nonempty) (hri : IsRIOrder l) :
    ((Finset.range l.length).filter (fun k => Nset l k = ∅)).card + (W \ prefixUnion l l.length).card
      ≤ numComponents W (l : Multiset (Finset α)) := by sorry
