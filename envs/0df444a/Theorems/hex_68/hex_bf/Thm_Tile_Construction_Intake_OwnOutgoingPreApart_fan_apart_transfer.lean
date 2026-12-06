-- Prove2me | Theorems.hex_68.hex_bf.Thm_Tile_Construction_Intake_OwnOutgoingPreApart_fan_apart_transfer
-- name    : Tile.Construction.Intake.OwnOutgoingPreApart.fan_apart_transfer
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:22:52.716556+00:00
-- url     : https://prove2.me/theorems/68bfa37f-3c0a-5c81-8f42-25084515d33b
-- title:
--   Lemma fan_apart_transfer (Intake.OwnOutgoingPreApart)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.OwnOutgoingPreApart.fan_apart_transfer` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.OwnOutgoingPreApart`). Source docstring: **The FAN row of a root `σ` with the FAN program of `ρ` misses every OUT pass of `ρ`.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/OwnOutgoingPreApart.lean#L55

import Definitions.hex_8c.hex_dc.Def_Tile_Construction_Dispatch_RootPhysicalFields_grp
import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnOutgoingPreApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef Occurrence NativeFrame SourcePiece StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At O_at)

open Tile.Construction.Dispatch.RootPhysicalFields (PhysicalProgramEq)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

theorem fan_apart_transfer {ρ σ : Root} (hpe : PhysicalProgramEq ρ σ)
    (hanch : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed ρ)
    (hcan : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay b : Fin 3)
        {s idx i : ℕ}
    {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hs : ρ.frame.turn.val = s % 4)
    (hA : At code.tiles.length ρ b s idx i P.context f) (hout : segAt b idx = .out)
    (ha : a ∈ P.moves f.turn) :
    ∀ m ∈ Tile.Construction.Intake.DeliveryMoves.fanMoves σ bay, m.1 ≠ f.place a.1 := by sorry

end OwnOutgoingPreApart

end Intake

end Construction

end Tile
