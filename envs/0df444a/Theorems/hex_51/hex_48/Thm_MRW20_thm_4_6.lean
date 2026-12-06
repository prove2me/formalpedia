-- Prove2me | Theorems.hex_51.hex_48.Thm_MRW20_thm_4_6
-- name    : MRW20.thm_4_6
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T22:20:55.429197+00:00
-- url     : https://prove2.me/theorems/51481543-986d-4751-8f74-e04a1f9357bd
-- title:
--   Theorem 4.6: a path ending far east of the seed is pumpable or fragile
-- statement:
--   Let $\mathcal T=(T,\sigma,1)$ and a producible path
--   $P=P_0\cdots P_{n-1}$ be as in Theorem 1.1. Suppose the last tile $P_{n-1}$ lies strictly east of every
--   other tile of $P$, and
--   $$x(P_{n-1})-x(q)\ \ge\ (4|T|)^{4|T|+1}\,(4|\sigma|+6)\qquad\text{for every seed position } q.$$
--   Then $P$ is pumpable or fragile.
--
--   This is the combinatorial core of Section 4. A path ending far east of the seed has many east-pointing
--   visible glue columns; counting their spans yields a shield or a pumping, and the Shield lemma finishes.
--   Theorem 1.1 follows by normalising an arbitrary long path to this form.
--
--   *Formalization Note.* "The easternmost one" is read as the *unique* easternmost tile of $P$, as in the
--   paper's own application. The distance condition is required against every
--   seed tile, which is the same as against the easternmost seed tile. The proof's frame normalisation
--   (westernmost tile at $x=0$) is internal (S09).
-- source:
--   P.-É. Meunier, D. Regnault, D. Woods, The program-size complexity of self-assembled paths, STOC 2020, https://arxiv.org/abs/2002.04012, Theorem 4.6 (Section 4). Lean source: github.com/xiangyazi24/tile at commit 6908db9385738a95b98fe98a5c1a4536b898e1aa, Tile.MRW20.theorem_4_6 (Tile/MRW20/Headline.lean).

import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_17.hex_b3.Def_Tile_MRW20_Visibility
import Definitions.hex_47.hex_29.Def_Tile_MRW20_Count_Cone
import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MRW20
theorem thm_4_6.{u} {Label : Type u} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (P : Tile.ATAM.Paths.TypedPath 2 S.glue.interactionLaw)
    (htemperature : S.TemperatureOne) (hP : Tile.MRW20.ProduciblePath S P)
    (heast : ∀ z ∈ P.nodes, z ≠ P.last → z.1 0 < P.last.1 0)
    (hfar : ∀ q ∈ S.seed.support,
      (Tile.MRW20.theorem46Bound S.tileSet.card S.seed.support.ncard : ℤ) ≤ P.last.1 0 - q 0) :
    Tile.MRW20.Pumpable S P ∨ Tile.MRW20.FragilePath S P := by sorry
end MRW20
