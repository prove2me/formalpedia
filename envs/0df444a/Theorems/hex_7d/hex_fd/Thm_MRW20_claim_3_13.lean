-- Prove2me | Theorems.hex_7d.hex_fd.Thm_MRW20_claim_3_13
-- name    : MRW20.claim_3_13
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T22:21:34.193453+00:00
-- url     : https://prove2.me/theorems/7dfd02e1-a6f8-42a5-adce-7f8cabebe69a
-- title:
--   Claim 3.13: the translated route lies in the region D
-- statement:
--   Let $P$ be a producible path of a temperature-1 aTAM system and
--   $(i,j,k)$ a shield for $P$ (Lemma 3.1) with $j<k$, where $P$ ends at $P_{k+1}$. Let $c$ be the cut of
--   the shield, $C$ its workspace (Definition 8), $D$ the closed region of Section 3.2, and $\hat r$ the
--   normalised route of Section 3.2. Then the translate of the embedding of the route lies in $D$:
--   $$E[\hat r]+\overrightarrow{P_iP_j}\ \subseteq\ D,$$
--   where every point, and every unit step, of the translated embedding lies on the closed right side of the
--   boundary of $D$.
--
--   Claim 3.13 is the geometric step that lets the route be copied one pumping vector ahead, and both arms
--   of the Lemma 3.1 proof consume it.
--
--   *Formalization Note.* The route $\hat r$ is the repaired, height-prioritised selection
--   (`Tile.MRW20.Route.cutRoute`; errata S20, S50, S52). The printed route family can be empty. $D$ and its
--   boundary are `IsShield.cutD`. The prefix normal form $|P|=k+2$ is the paper's standing assumption of
--   Section 3.
-- source:
--   P.-É. Meunier, D. Regnault, D. Woods, The program-size complexity of self-assembled paths, STOC 2020, https://arxiv.org/abs/2002.04012, Claim 3.13 (Section 3.2, in the proof of Lemma 3.1). Lean source: github.com/xiangyazi24/tile at commit 6908db9385738a95b98fe98a5c1a4536b898e1aa, Tile.MRW20.Route.translatedRouteInD_rows (Tile/MRW20/RouteRegionDeparture.lean).

import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_b5.hex_db.Def_Tile_ATAM_Glue
import Definitions.hex_a3.hex_ca.Def_Tile_ATAM_Paths_Anchored
import Definitions.hex_b4.hex_d2.Def_Tile_MRW20_Shield
import Definitions.hex_c3.hex_fc.Def_Tile_MRW20_RouteRegion
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MRW20
theorem claim_3_13.{u} {Label : Type u} [DecidableEq Label] :
    ∀ (S : Tile.ATAM.System 2 Label), S.TemperatureOne →
      ∀ (parent : Tile.ATAM.Paths.Node 2 (Tile.ATAM.GluePort Label))
        (P : Tile.ATAM.Paths.TypedPath 2 S.glue.interactionLaw),
        Tile.ATAM.Paths.SeedAnchored S parent P →
        ∀ (i j k : ℕ) (h : Tile.MRW20.IsShield S P i j k),
          P.nodes.length = k + 2 → j < k → Tile.MRW20.Route.TranslatedRouteInD h := by sorry
end MRW20
