-- Prove2me | Theorems.hex_88.hex_c4.Thm_MRW20_cor_1_2
-- name    : MRW20.cor_1_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T22:17:40.214202+00:00
-- url     : https://prove2.me/theorems/88c4dfc4-9ab6-4290-86d7-042cf97b1f2b
-- title:
--   Corollary 1.2: the 2HAM dichotomy (finitary form)
-- statement:
--   Let $\mathcal H=(T,1)$ be a system of the two-dimensional Two-Handed Assembly Model at temperature $1$.
--   $T$ is a finite set of tile types, with glues and binding as in the aTAM. An *assembly* is a placement of
--   tiles of $T$ on $\mathbb Z^2$ (not required to be finite) that is nonempty, connected and $1$-stable; a
--   *supertile* is an assembly up to translation. *Producible* supertiles are defined inductively: every
--   single tile of $T$ is producible, and two producible supertiles that can be translated, without
--   rotation, to touch without overlapping, with a connected $1$-stable union, combine into a producible
--   supertile. Producible supertiles therefore have finite combination histories from single tiles. A
--   finite path $P$ (as in Theorem 1.1) is *producible* by $\mathcal H$ when some producible supertile has a
--   representative containing a translate of $P$ with exactly $P$'s tile types.
--
--   $P$ is *pumpable* when, for some $i<j$, the pumping of $P$ between $i$ and $j$ is an infinite path each
--   of whose finite prefixes is producible in the sense just defined (the producing supertile may depend on
--   the prefix). $P$ is *fragile* when some producible supertile has a representative and a translation
--   vector $v$ such that the representative places the first tile of $P$ at its position in $P+v$ and, in
--   the same frame, places at some position of $P+v$ a tile different from the corresponding tile of $P+v$. If
--   $$\max_{a,b}|x(P_b)-x(P_a)|\ \ge\ (88|T|)^{4|T|+1}-1\quad\text{or}\quad\max_{a,b}|y(P_b)-y(P_a)|\ \ge\ (88|T|)^{4|T|+1}-1,$$
--   then $P$ is pumpable or fragile.
--
--   The corollary transfers Theorem 1.1 to hierarchical self-assembly. At temperature $1$, aTAM growth
--   from a one-tile seed is simulated by 2HAM growth, so the aTAM dichotomy, applied with $|\sigma|=1$,
--   yields the 2HAM dichotomy with the stated constant.
--
--   *Formalization Note.* The paper gives only informal 2HAM definitions and refers
--   to [6, 8, 15]. The formal choices are: supertiles are translation classes of legal assemblies (inventory,
--   nonempty connected support, $1$-stable; no finiteness field), combination is disjoint translation with a
--   connected $1$-stable union, and production is the inductive closure from single tiles. Path
--   producibility means occurrence inside a produced supertile. The fragility witness is anchored at the
--   first tile of $P$ in one frame; this is stronger than an unanchored translated conflict, which could be
--   produced in an unrelated frame. Threshold: the paper prints "height or width at least
--   $(88|T|)^{4|T|+1}$". As in Theorem 1.1 (errata S16) the nodes assume coordinate extent at least
--   $(88|T|)^{4|T|+1}-1$. If width counts occupied columns, this is exactly the printed hypothesis; if width is
--   read as the coordinate extent itself, the nodes are a one-unit strengthening and the printed form follows
--   by monotonicity. The same holds for the three extensions. In `cor_1_2` the
--   pumped ray's prefixes may be produced by different supertiles; the source upgrades this to the coherent
--   omega form (`omegaPumpable_of_prefixPumpable`), which is why the omega nodes are proved from the
--   prefix nodes.
-- source:
--   P.-É. Meunier, D. Regnault, D. Woods, The program-size complexity of self-assembled paths, STOC 2020, https://arxiv.org/abs/2002.04012, Corollary 1.2 (Section 1; proof sketch in Appendix A). Lean source: github.com/xiangyazi24/tile at commit 6908db9385738a95b98fe98a5c1a4536b898e1aa, Tile.MRW20.corollary_1_2 (Tile/MRW20/Corollary12Headline.lean).

import Definitions.hex_e8.hex_a0.Def_Tile_TwoHAM_Basic
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_47.hex_58.Def_Tile_MRW20_Transport
import Definitions.hex_b9.hex_1b.Def_Tile_MRW20_Corollary12
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MRW20
theorem cor_1_2.{u} {Label : Type u} [DecidableEq Label]
    (H : Tile.TwoHAM.System 2 Label)
    (P : Tile.ATAM.Paths.TypedPath 2 H.glue.interactionLaw)
    (hP : H.PathProducible P)
    (hlarge :
      Tile.MRW20.ExtentAtLeast P.nodes 0 ((Tile.MRW20.corollary12Bound H.tileSet.card : ℤ) - 1) ∨
        Tile.MRW20.ExtentAtLeast P.nodes 1 ((Tile.MRW20.corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.PrefixPumpable P ∨ H.Fragile2HAM P := by sorry
end MRW20
