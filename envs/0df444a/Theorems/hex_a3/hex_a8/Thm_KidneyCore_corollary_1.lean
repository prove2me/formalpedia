-- Prove2me | Theorems.hex_a3.hex_a8.Thm_KidneyCore_corollary_1
-- name    : KidneyCore.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:49.953832+00:00
-- url     : https://prove2.me/theorems/a3a80e5e-4c46-5c34-8381-7478eec2f0d6
-- title:
--   Corollary 1 — $t$ donors suffice in a pairwise $t$-type economy
-- statement:
--   Every (well-formed) pairwise partition exchange economy whose directed compatibility graph is representable with $t$ types has a nonempty $t$-supplemented core.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.10725v2, Corollary 1

import Definitions.hex_c3.hex_dc.Def_KidneyCore_Augmentation
import Definitions.hex_ec.hex_9a.Def_KidneyCore_HasTypeRepresentation

namespace KidneyCore

/-- Corollary 1, arXiv:2602.10725v2, p. 48: a pairwise `t`-type economy has a nonempty
`t`-supplemented core. -/
theorem corollary_1 {Org V : Type*} [Fintype Org] [Fintype V]
    (E : Economy Org V) (hE : E.WellFormed) (t : ℕ)
    (hpairwise : E.graph.cycleBound = 2)
    (htype : HasTypeRepresentation E.graph t) :
    HasSupplementedCoreAtMost E t := by sorry

end KidneyCore
