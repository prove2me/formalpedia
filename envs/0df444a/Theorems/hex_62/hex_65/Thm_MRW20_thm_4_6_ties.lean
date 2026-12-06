-- Prove2me | Theorems.hex_62.hex_65.Thm_MRW20_thm_4_6_ties
-- name    : MRW20.thm_4_6_ties
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-28T14:50:43.803174+00:00
-- url     : https://prove2.me/theorems/626535ac-9c1a-508a-86fd-da5f4fe26925
-- title:
--   Theorem 4.6, ties allowed: the last tile need not be the only easternmost tile
-- statement:
--   Let $\mathcal T=(T,\sigma,1)$ and a producible path $P=P_0\cdots P_{n-1}$ be as in Theorem 1.1. Suppose no tile of $P$ lies east of the last tile $P_{n-1}$ (other tiles of $P$ may lie in the same column), and
--   $$x(P_{n-1})-x(q)\ \ge\ (4|T|)^{4|T|+1}\,(4|\sigma|+6)\qquad\text{for every seed position } q.$$
--   Then $P$ is pumpable or fragile.
--
--   This is Theorem 4.6 read as the printed sentence states it, with "the final tile is the easternmost one" taken weakly: the hypothesis on the other tiles is $x(z)\le x(P_{n-1})$ instead of $x(z)<x(P_{n-1})$. The strict form, in which the last tile is the unique easternmost tile, is the theorem `MRW20.thm_4_6`, and the present statement implies it.
--
--   *Proof idea.* Apply the strict form to the prefix of $P$ that ends at its first visit to the last column. That prefix ends in its unique easternmost tile and is a producible path with the same distance bound. Pumpability and fragility of a prefix are inherited by the whole path.
-- source:
--   P.-É. Meunier, D. Regnault, D. Woods, The program-size complexity of self-assembled paths, STOC 2020, https://arxiv.org/abs/2002.04012 (v1), p. 47, Theorem 4.6 (Section 4.4), weak form of the easternmost hypothesis. Lean source: github.com/xiangyazi24/tile at commit 6908db9385738a95b98fe98a5c1a4536b898e1aa, Tile.MRW20.theorem_4_6_public (Tile/MRW20/Section4Public.lean).

import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_17.hex_b3.Def_Tile_MRW20_Visibility
import Definitions.hex_47.hex_29.Def_Tile_MRW20_Count_Cone
import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MRW20
theorem thm_4_6_ties.{u} {Label : Type u} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (P : Tile.ATAM.Paths.TypedPath 2 S.glue.interactionLaw)
    (htemperature : S.TemperatureOne) (hP : Tile.MRW20.ProduciblePath S P)
    (heast : ∀ z ∈ P.nodes, z.1 0 ≤ P.last.1 0)
    (hfar : ∀ q ∈ S.seed.support,
      (Tile.MRW20.theorem46Bound S.tileSet.card S.seed.support.ncard : ℤ) ≤ P.last.1 0 - q 0) :
    Tile.MRW20.Pumpable S P ∨ Tile.MRW20.FragilePath S P := by sorry
end MRW20
