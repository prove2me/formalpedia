-- Prove2me | Theorems.hex_6a.hex_85.Thm_MRW20_cor_1_2_ray
-- name    : MRW20.cor_1_2_ray
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T22:18:23.266204+00:00
-- url     : https://prove2.me/theorems/6a85ec47-ee5c-453f-9db0-8993559c8db2
-- title:
--   Corollary 1.2 for one-way-infinite paths (extension)
-- statement:
--   Let $\mathcal H=(T,1)$ be a temperature-1 system of the two-dimensional Two-Handed Assembly Model, with assemblies, supertiles, producibility, pumping and fragility as in Corollary 1.2 (milestone `MRW20.cor_1_2`). Let $R=R_0R_1R_2\cdots$ be a one-way-infinite path (pairwise distinct positions, consecutive tiles adjacent and binding) every finite prefix of which is producible by $\mathcal H$. If two tiles of $R$ differ by at least $(88|T|)^{4|T|+1}-1$ in the $x$-coordinate or in the $y$-coordinate, then some finite prefix of $R$ is pumpable as in Corollary 1.2, or some producible supertile has a representative and a vector $v$ placing $R_0$ at its position in $R+v$ and, in the same frame, a tile different from $R_n$ at the position of $R_n+v$ for some $n$.
--
--   This extension is not printed in the paper as a separate statement: it is Corollary 1.2 for the infinite paths that the paper's Definition 1 admits.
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
--   P.-É. Meunier, D. Regnault, D. Woods, The program-size complexity of self-assembled paths, STOC 2020, https://arxiv.org/abs/2002.04012, Corollary 1.2 with Definition 1 (infinite paths); Appendix A. Lean source: github.com/xiangyazi24/tile at commit 6908db9385738a95b98fe98a5c1a4536b898e1aa, Tile.MRW20.corollary_1_2_ray (Tile/MRW20/Corollary12Headline.lean).

import Definitions.hex_e8.hex_a0.Def_Tile_TwoHAM_Basic
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_47.hex_58.Def_Tile_MRW20_Transport
import Definitions.hex_b9.hex_1b.Def_Tile_MRW20_Corollary12
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MRW20
theorem cor_1_2_ray.{u} {Label : Type u} [DecidableEq Label]
    (H : Tile.TwoHAM.System 2 Label)
    (R : Tile.ATAM.Paths.TypedRay 2 H.glue.interactionLaw)
    (hR : H.PrefixRayProducible R)
    (hlarge :
      Tile.MRW20.RayExtentAtLeast R 0 ((Tile.MRW20.corollary12Bound H.tileSet.card : ℤ) - 1) ∨
        Tile.MRW20.RayExtentAtLeast R 1 ((Tile.MRW20.corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.RayPrefixPumpable R ∨ H.RayFragile2HAM R := by sorry
end MRW20
