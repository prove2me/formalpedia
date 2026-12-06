-- Prove2me | Theorems.hex_94.hex_21.Thm_Tile_Construction_Return_CdInstalledRepair_native_hit
-- name    : Tile.Construction.Return.CdInstalledRepair.native_hit
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:08:37.446963+00:00
-- url     : https://prove2.me/theorems/9421f670-9fcc-544a-ab52-6a81ac3ab705
-- title:
--   Lemma native_hit (Return.CdInstalledRepair)
-- statement:
--   Auxiliary lemma `Tile.Construction.Return.CdInstalledRepair.native_hit` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Return.CdInstalledRepair`). Source docstring: The extra KONN BSTOP face and gate BF face cannot match a CD port. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/CdInstalledRepair.lean#L934

import Definitions.hex_6e.hex_11.Def_Tile_Construction_Native_GateFibre4
import Definitions.hex_87.hex_08.Def_Tile_Construction_Return_CdInstalledRepair
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Return.CdInstalledRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime (Port Role sourceFaces xp xm yp ym zp zm)

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn startT)

open Tile.Construction.Return.RetNativeJ (fN sideImg sideName rotD)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.CdNativeJ (RT tileOf konnTile gateTile refSys refStock)

open Tile.Construction.Return.CdCoherence (portName spellCD)

open Tile.Construction.Native.GateFibre4 (CdSpellRel)

open Tile.Construction.Family.AlphabetPresenter (ZStem)

noncomputable section

section StartSearch

attribute [local irreducible] Tile.Construction.Return.Generated.startT

end StartSearch

section TextCertificates

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

end TextCertificates

theorem native_hit (hstart : StartShape) (s : Fin 4) (a : RT) (e : Direction 3) (p : Port) :
    fCS' s (spellCD 2 s) (tileOf a) (rotD 2 s e) = some (cdLabel s p) ↔
      tileOf a e = some p := by sorry

end

end CdInstalledRepair

end Return

end Construction

end Tile
