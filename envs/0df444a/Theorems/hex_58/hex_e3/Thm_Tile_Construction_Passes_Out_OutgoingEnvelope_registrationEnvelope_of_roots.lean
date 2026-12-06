-- Prove2me | Theorems.hex_58.hex_e3.Thm_Tile_Construction_Passes_Out_OutgoingEnvelope_registrationEnvelope_of_roots
-- name    : Tile.Construction.Passes.Out.OutgoingEnvelope.registrationEnvelope_of_roots
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:23:56.687467+00:00
-- url     : https://prove2.me/theorems/58e3c598-7ff0-4435-b695-3acad3d9a470
-- title:
--   Lemma registrationEnvelope_of_roots (Passes.Out.OutgoingEnvelope)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Out.OutgoingEnvelope.registrationEnvelope_of_roots` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Out.OutgoingEnvelope`). Source docstring: **`RegistrationEnvelope`** from `RootsCanonical` (and W3): the dispatch half is the checked `Tile.Construction.Dispatch.Cube.dispatchCube`, the outgoing clause E4 is `outgoingFromDispatch`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/OutgoingEnvelope.lean#L1274

import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

theorem registrationEnvelope_of_roots
    (roots : Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed) :
    Tile.Construction.Invariant.RootOwnership.RegistrationEnvelope code hcode hseed := by sorry

end OutgoingEnvelope

end Out

end Passes

end Construction

end Tile

end
