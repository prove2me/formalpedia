-- Prove2me | Theorems.hex_6c.hex_01.Thm_Tile_Construction_Platform_PointwiseUniversalReduction_i2_of_open
-- name    : Tile.Construction.Platform.PointwiseUniversalReduction.i2_of_open
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:11:40.719827+00:00
-- url     : https://prove2.me/theorems/6c01ee20-8d1a-5b14-9563-ce26b7aa3ac8
-- title:
--   Theorem 1.3 for the fixed platform, given the orientation certificate
-- statement:
--   If the orientation ledger `I2Open` holds (its single field: an orientation certificate of the static paper construction exists, `PaperStatic.ExistsCertificate`), then the fixed three-dimensional platform $U$ is pointwise intrinsically universal at temperature $1$ for the two-dimensional aTAM systems at temperature $1$ with finite seeds. The proof assembles the simulation from the residue absorption and header closures of the installed contracts, the certified semantics of the platform and the joint sender/material authentication obtained from the certificate.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Platform/PointwiseUniversalReduction.lean#L147

import Definitions.hex_ea.hex_68.Def_Tile_Construction_Platform_PointwiseUniversalReduction
import Definitions.hex_07.hex_19.Def_Tile_Simulation_IntrinsicUniversality_part2
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Platform.PointwiseUniversalReduction

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

theorem i2_of_open (h : I2Open) :
    PointwiseUniversalAt Tile.Construction.Platform.Platform.platform 1
        Tile.Construction.Encoding.GridLayout.slice
      FiniteSeedTemperatureOneATAM.{u} := by sorry

end

end PointwiseUniversalReduction

end Platform

end Construction

end Tile
