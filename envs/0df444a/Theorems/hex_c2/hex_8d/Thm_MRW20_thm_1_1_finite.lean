-- Prove2me | Theorems.hex_c2.hex_8d.Thm_MRW20_thm_1_1_finite
-- name    : MRW20.thm_1_1_finite
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T22:16:36.80621+00:00
-- url     : https://prove2.me/theorems/c28d702f-123c-41d2-81f6-867b2dbe69e2
-- title:
--   Theorem 1.1: long temperature-1 paths are pumpable or fragile
-- statement:
--   Let $\mathcal T=(T,\sigma,1)$ be a tile assembly system of the two-dimensional abstract Tile Assembly
--   Model at temperature $1$. $T$ is a finite set of tile types. A tile type is a unit square of fixed
--   orientation whose four sides carry glues; two abutting sides bind, with positive strength, exactly when
--   they carry the same glue of positive strength. The seed $\sigma$ is a finite, connected, $1$-stable
--   assembly of tiles of $T$ on $\mathbb Z^2$. Write $|T|$ for the number of tile types and $|\sigma|$ for
--   the number of seed tiles. A path $P=P_0P_1\cdots P_{n-1}$ is a sequence of tiles at pairwise distinct
--   positions of $\mathbb Z^2$ in which consecutive tiles are adjacent and bind with positive strength.
--   $P$ is *producible* by $\mathcal T$ when all its tile types lie in $T$, none of its positions is
--   occupied by $\sigma$, and $P_0$ binds to a tile of $\sigma$. $P$ is *fragile* when some assembly
--   producible from $\sigma$ places, at a position of $P$, a tile type different from the one $P$ places
--   there. For $0\le i<j<n$, the *pumping of $P$ between $i$ and $j$* is the infinite sequence
--   $P_0\cdots P_j$ followed by the blocks $P_{i+1}\cdots P_j$ translated by
--   $d\cdot\overrightarrow{P_iP_j}$ for $d=1,2,\dots$. $P$ is *pumpable* when, for some $i<j$, this
--   sequence is an infinite path producible by $\mathcal T$. Let
--   $B=(8|T|)^{4|T|+1}(5|\sigma|+6)$. If
--   $$\max_{a,b}\bigl|x(P_b)-x(P_a)\bigr|\ \ge\ B-1\qquad\text{or}\qquad\max_{a,b}\bigl|y(P_b)-y(P_a)\bigr|\ \ge\ B-1,$$
--   then $P$ is pumpable or fragile.
--
--   This is the main theorem of the paper. At temperature $1$ in the aTAM, a path that spans a distance
--   exponential in the number of tile types (and linear in the seed size) either repeats periodically
--   forever or can be blocked by a competing producible assembly. In particular, a temperature-1 system
--   cannot use its tile types to grow an arbitrarily long path in a controlled, non-repetitive way. That
--   is the program-size lower bound the title refers to.
--
--   *Formalization Note.* The paper does not define "width" or "height". The statement uses the coordinate
--   extent of $P$ (largest difference of the $x$-, resp. $y$-coordinates of two of its tiles) and requires
--   only $B-1$. This covers both the extent reading and the inclusive count of occupied columns or rows
--   (errata MRW20-S16). Producibility follows the paper's prose, which includes the condition
--   that $P_0$ binds to a tile of $\sigma$. The display omits that condition (errata S04); from
--   the stated conditions $\sigma\cup P$ is then produced by single-tile attachments. Pumpability requires
--   the pumped sequence itself to be a seed-anchored infinite producible path (Definition 6). Fragility is
--   witnessed by a finitely produced assembly that places a *different tile* at a position of $P$; this is
--   equivalent to the paper's Definition 4 with arbitrary producible assemblies. The seed is finite and
--   $|\sigma|$ is its number of tiles. Several auxiliary steps of the printed proof are false as printed
--   and were repaired (errata ledger `docs/errata/mrw20.md` of the source repository); the theorem itself keeps the printed constant.
-- source:
--   P.-É. Meunier, D. Regnault, D. Woods, The program-size complexity of self-assembled paths, STOC 2020, https://arxiv.org/abs/2002.04012, Theorem 1.1 (Section 1; proof in Section 4). Lean source: github.com/xiangyazi24/tile at commit 6908db9385738a95b98fe98a5c1a4536b898e1aa, Tile.MRW20.theorem_1_1_finite (Tile/MRW20/Headline.lean).

import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_17.hex_b3.Def_Tile_MRW20_Visibility
import Definitions.hex_47.hex_58.Def_Tile_MRW20_Transport
import Definitions.hex_63.hex_5d.Def_Tile_MRW20_Main
import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MRW20
theorem thm_1_1_finite.{u} {Label : Type u} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemperature : S.TemperatureOne)
    (P : Tile.ATAM.Paths.TypedPath 2 S.glue.interactionLaw)
    (hP : Tile.MRW20.ProduciblePath S P)
    (hlarge :
      Tile.MRW20.ExtentAtLeast P.nodes 0
          ((Tile.MRW20.theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1) ∨
        Tile.MRW20.ExtentAtLeast P.nodes 1
          ((Tile.MRW20.theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1)) :
    Tile.MRW20.Pumpable S P ∨ Tile.MRW20.FragilePath S P := by sorry
end MRW20
