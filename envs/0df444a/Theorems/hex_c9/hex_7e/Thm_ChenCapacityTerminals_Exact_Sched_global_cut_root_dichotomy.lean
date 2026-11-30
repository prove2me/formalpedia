-- Prove2me | Theorems.hex_c9.hex_7e.Thm_ChenCapacityTerminals_Exact_Sched_global_cut_root_dichotomy
-- name    : ChenCapacityTerminals.Exact.Sched.global_cut_root_dichotomy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:18:35.922223+00:00
-- url     : https://prove2.me/theorems/c97ee77a-090f-5749-9737-3884ee389f45
-- title:
--   Every directed cut is rooted in $G$ or, complemented, rooted in $G^{\mathrm{rev}}$ with the same value
-- statement:
--   This is the reduction of global minimum cut to two rooted computations in Section 4 of the source: "For a global cut, run the rooted algorithm on $G$ and $G^{\mathrm{rev}}$ with the same arbitrary root. Every directed cut either has its sink side excluding $r$ in the original graph or has its complementary sink side excluding $r$ in the reversal."
--
--   Let $G$ be a valid directed network on the vertex set $V$, with cut function $f$, and let $G^{\mathrm{rev}}$ be its reversal, with cut function $f^{\mathrm{rev}}$. Fix an arbitrary root $r\in V$. Let $X$ be a global sink side, that is, $\emptyset\ne X\subsetneq V$. Then at least one of the following holds:
--   1. $X$ is a rooted sink side of $G$: $X\subseteq V$, $X\ne\emptyset$ and $r\notin X$;
--   2. $V\setminus X$ is a rooted sink side of $G^{\mathrm{rev}}$ with the same value:
--   $$
--   f^{\mathrm{rev}}(V\setminus X)=f(X).
--   $$
--
--   So the rooted problems on $G$ and $G^{\mathrm{rev}}$ together cover every directed cut of $G$. This is why the cheaper of the two rooted answers, with the reversal's answer complemented back, is a global minimum cut.
--
--   **Formalization Note.** Rooted and global sides are the mission predicates `RootSide` and `GlobalSide`, and the reversal is `reverseNetwork`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, p. 9: 'For a global cut, run the rooted algorithm on G and G^rev with the same arbitrary root. Every directed cut either has its sink side excluding r in the original graph or has its complementary sink side excluding r in the reversal.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem global_cut_root_dichotomy (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices) (X : Finset ℕ)
    (hX : GlobalSide G X) :
    -- every directed cut has its sink side excluding r in G ...
    RootSide G r X ∨
    -- ... or its complementary sink side excluding r in the reversal, with the same value
    (RootSide (reverseNetwork G) r (G.vertices \ X) ∧
      cut (reverseNetwork G) (G.vertices \ X) = cut G X) := by sorry

end ChenCapacityTerminals.Exact.Sched
