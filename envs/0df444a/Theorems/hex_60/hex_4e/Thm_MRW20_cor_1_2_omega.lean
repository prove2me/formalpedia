-- Prove2me | Theorems.hex_60.hex_4e.Thm_MRW20_cor_1_2_omega
-- name    : MRW20.cor_1_2_omega
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T22:19:00.654005+00:00
-- url     : https://prove2.me/theorems/604e45e2-edbc-4637-af85-4a8c55aa3cea
-- title:
--   Corollary 1.2 with a coherent infinite pumped assembly (extension)
-- statement:
--   Let $\mathcal H=(T,1)$ and a finite path $P$ producible by $\mathcal H$ be as in Corollary 1.2 (milestone `MRW20.cor_1_2`). If two tiles of $P$ differ by at least $(88|T|)^{4|T|+1}-1$ in the $x$-coordinate or in the $y$-coordinate, then there are indices $i<j$, an assembly $\alpha$, a vector $v$ and a sequence $\alpha_0\subseteq\alpha_1\subseteq\cdots$ of assemblies, each separately producible (each has its own finite combination history; an inclusion $\alpha_n\subseteq\alpha_{n+1}$ need not be a single combination step), whose union is $\alpha$, such that $\alpha$ consists exactly of the tiles of the pumping of $P$ between $i$ and $j$, translated by $v$, or $P$ is fragile as in Corollary 1.2.
--
--   This is a strengthening of Corollary 1.2, not printed in the paper as a separate statement. It reads the single infinite producible assembly $\alpha$ of the paper's proof sketch (Appendix A) through an added *countable-limit* notion (`OmegaLimit`), which is not standard 2HAM production.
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
--   P.-É. Meunier, D. Regnault, D. Woods, The program-size complexity of self-assembled paths, STOC 2020, https://arxiv.org/abs/2002.04012, Corollary 1.2; the infinite assembly of the Appendix A sketch. Lean source: github.com/xiangyazi24/tile at commit 6908db9385738a95b98fe98a5c1a4536b898e1aa, Tile.MRW20.corollary_1_2_omega (Tile/MRW20/Corollary12Headline.lean).

import Definitions.hex_e8.hex_a0.Def_Tile_TwoHAM_Basic
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_47.hex_58.Def_Tile_MRW20_Transport
import Definitions.hex_b9.hex_1b.Def_Tile_MRW20_Corollary12
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MRW20
theorem cor_1_2_omega.{u} {Label : Type u} [DecidableEq Label]
    (H : Tile.TwoHAM.System 2 Label)
    (P : Tile.ATAM.Paths.TypedPath 2 H.glue.interactionLaw)
    (hP : H.PathProducible P)
    (hlarge :
      Tile.MRW20.ExtentAtLeast P.nodes 0 ((Tile.MRW20.corollary12Bound H.tileSet.card : ℤ) - 1) ∨
        Tile.MRW20.ExtentAtLeast P.nodes 1 ((Tile.MRW20.corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.OmegaPumpable P ∨ H.Fragile2HAM P := by sorry
end MRW20
