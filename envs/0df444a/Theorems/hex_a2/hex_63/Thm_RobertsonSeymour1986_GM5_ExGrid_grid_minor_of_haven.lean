-- Prove2me | Theorems.hex_a2.hex_63.Thm_RobertsonSeymour1986_GM5_ExGrid_grid_minor_of_haven
-- name    : RobertsonSeymour1986.GM5.ExGrid.grid_minor_of_haven
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:28:20.689219+00:00
-- url     : https://prove2.me/theorems/a263998f-c6ed-5de4-ab9e-5d806b157c53
-- title:
--   A haven of order $K_{\mathrm{big}}(r)$ forces an $r\times r$ grid minor
-- statement:
--   Let $r\ge2$ and let $G$ be a finite graph with a haven of order $K\ge K_{\mathrm{big}}(r)$. Then $G$ has the $r\times r$ grid as a minor.
--
--   Combined with the Seymour–Thomas duality (a graph of tree-width larger than $w$ has a haven of order $w+2$), this is the excluded grid theorem: graphs without an $r\times r$ grid minor have tree-width less than $K_{\mathrm{big}}(r)$.
-- source:
--   Diestel, Jensen, Gorbunov, Thomassen, Highly connected sets and the excluded grid theorem, J. Combin. Theory Ser. B 75 (1999) 61-73, Theorem 9 and Theorem 2; Robertson-Seymour, Graph Minors V, (7.3).

import Mathlib
import Definitions.hex_54.hex_1c.Def_DvorakNorin2018_HavenCloudConfiguration
import Definitions.hex_75.hex_f5.Def_RobertsonSeymour1986_GM5_IsMinor
import Definitions.hex_54.hex_22.Def_RobertsonSeymour1986_GM5_grid
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs

namespace RobertsonSeymour1986.GM5.ExGrid

theorem grid_minor_of_haven (r : ℕ) (hr : 2 ≤ r) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (K : ℕ) (β : Finset V → Finset V)
    (hβ : StableMSR.Recovery.Havens.Haven G K β) (hK : Kbig r ≤ K) : IsMinor (grid r) G := by sorry

end RobertsonSeymour1986.GM5.ExGrid
