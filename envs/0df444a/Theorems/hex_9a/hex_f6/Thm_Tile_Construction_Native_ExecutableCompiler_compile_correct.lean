-- Prove2me | Theorems.hex_9a.hex_f6.Thm_Tile_Construction_Native_ExecutableCompiler_compile_correct
-- name    : Tile.Construction.Native.ExecutableCompiler.compile_correct
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:43:52.699789+00:00
-- url     : https://prove2.me/theorems/9af6b5f7-5058-54e6-982d-d38fc1cc798c
-- title:
--   The compiler of Theorem 1.3 is correct on every temperature-1 target
-- statement:
--   For every valid canonical code of a two-dimensional target system of temperature $1$, the program emitted by `compile` is adequate for the fixed platform $U$: $U$ seeded with it at temperature $1$ simulates the decoded target (Definition 2.4, with the 3D clean-mapping reading) under the target plane embedding $z=0$.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/ExecutableCompiler.lean#L135

import Definitions.hex_9b.hex_ca.Def_Tile_Construction_Native_ExecutableCompiler_grp
import Definitions.hex_c4.hex_39.Def_Tile_Simulation_CanonicalProgram
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Native.ExecutableCompiler

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Simulation.CanonicalSingletonRoot

open Tile.Simulation.SeedListReplay Tile.Simulation.SeedListSearch

open Tile.Simulation.BlockEnvelope

open Tile.Construction.Native.ProgramSerialization (decoderRows)

open Tile.Construction.Native.SeedRaw (nativeSeedRaw)

open Tile.Construction.Native.SingletonCompiler (compileSingleton)

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex
  Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem compile_correct (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) :
    ProgramAdequate Tile.Construction.Platform.Platform.platform
        Tile.Construction.Platform.Platform.tileIndex 1 Nat.one_pos
      Tile.Construction.Encoding.GridLayout.slice code hcode (compile code) := by sorry

end

end ExecutableCompiler

end Native

end Construction

end Tile
