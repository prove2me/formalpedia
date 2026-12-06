-- Prove2me | Theorems.hex_97.hex_62.Thm_Tile_Construction_Probe_TailOwnPlatform_recv_z10b
-- name    : Tile.Construction.Probe.TailOwnPlatform.recv_z10b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T13:45:20.248005+00:00
-- url     : https://prove2.me/theorems/97621a62-8de1-5936-96f9-b3bd94f2d5b9
-- title:
--   Lemma recv_z10b (Probe.TailOwnPlatform)
-- statement:
--   Auxiliary lemma `Tile.Construction.Probe.TailOwnPlatform.recv_z10b` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Probe.TailOwnPlatform`). Source docstring: **The installed Z10B fibre** at a framed closed class label. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/TailOwnPlatform.lean#L177

import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Probe.TailOwnPlatform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zp)

open Tile.Construction.FrameZero.ApexSeamRepair (seamRepairAll)

open Tile.Construction.Frames.Frozen (label tile)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnFibre

open Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Construction.FrameZero.ProbeTailOwnBase

theorem recv_z10b (j' j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ) (d0 : Direction 3) :
    Recv (Inv.family (.z10b j')) (turn j d0) (label j ℓ) =
      if j' = j then (Tile.Construction.FrameZero.Z10BStructural.base.fibre d0 (some ℓ)).image
                      (inst j) else ∅ := by sorry

end TailOwnPlatform

end Probe

end Construction

end Tile
