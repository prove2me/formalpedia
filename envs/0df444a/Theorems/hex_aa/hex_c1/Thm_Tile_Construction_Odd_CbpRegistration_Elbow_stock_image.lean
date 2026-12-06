-- Prove2me | Theorems.hex_aa.hex_c1.Thm_Tile_Construction_Odd_CbpRegistration_Elbow_stock_image
-- name    : Tile.Construction.Odd.CbpRegistration.Elbow.stock_image
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:28:26.578321+00:00
-- url     : https://prove2.me/theorems/aac17354-56ed-4f69-bdaa-9e08041aa3f1
-- title:
--   Lemma stock_image (Odd.CbpRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Odd.CbpRegistration.Elbow.stock_image` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Odd.CbpRegistration`). Source docstring: Every old numeric tile also has an actual elbowed-stock image. The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Odd/CbpRegistration.lean#L572

import Definitions.hex_af.hex_ca.Def_Tile_Construction_Odd_OutRegistration_grp
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Odd.CbpRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts (Admitted)

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit SourceSuccessor)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.Select.Data (occList)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

namespace Elbow

theorem stock_image (side : Fin 4) (u : PTile)
    (hu : u ∈ (Tile.Construction.Family.Select.oddData side).stock) :
    ∃ v ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock, TileTransport u v := by sorry

end Elbow

end

end CbpRegistration

end Odd

end Construction

end Tile
