-- Prove2me | Theorems.hex_5d.hex_60.Thm_Tile_Construction_Family_GateFibre3_q6e_free
-- name    : Tile.Construction.Family.GateFibre3.q6e_free
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:01:00.611274+00:00
-- url     : https://prove2.me/theorems/5d603945-272d-54b9-98e4-40ea9f910b4d
-- title:
--   Lemma q6e_free (Family.GateFibre3)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.GateFibre3.q6e_free` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.GateFibre3`). Source docstring: **`.q6e` is free of the target label**, every frame: every face label of the structural `Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j` begins with a stem of `Tile.Construction.Prefix.EvenSourceLabels.stemsC`. The codebook argument `hcb` of the former literal family is no longer read. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/GateFibre3.lean#L2847

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Tile.Construction.Return.CdNativeJ (gateTile)

set_option autoImplicit false

namespace Tile.Construction.Family.GateFibre3

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

open Tile.Construction.Native.QT (rhoPow)

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

section F

open Tile.Construction.Family.F0TaggedCore

end F

namespace FLCZ10B

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end FLCZ10B

section Seed

open Tile.Construction.Family.Seed

end Seed

section Drp

open Tile.Construction.Labels.DRPString

open Tile.Construction.Seed.RootedNative (Pre)

end Drp

section CBP

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative (CBPNative cbpLft CBPCodebookNamespaced Pre)

end CBP

section Q6E

set_option linter.unusedVariables false in
theorem q6e_free (hcb : Q6ECodebookGate) (s frame j : Fin 4) : ClimbFree s frame (.q6e j) := by sorry

end Q6E

end GateFibre3

end Family

end Construction

end Tile
