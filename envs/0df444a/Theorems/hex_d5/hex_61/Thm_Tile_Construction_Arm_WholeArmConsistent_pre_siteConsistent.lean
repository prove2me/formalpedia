-- Prove2me | Theorems.hex_d5.hex_61.Thm_Tile_Construction_Arm_WholeArmConsistent_pre_siteConsistent
-- name    : Tile.Construction.Arm.WholeArmConsistent.pre_siteConsistent
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:07:46.6128+00:00
-- url     : https://prove2.me/theorems/d561b67b-332f-5182-863d-dbc681435096
-- title:
--   Lemma pre_siteConsistent (Arm.WholeArmConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Arm.WholeArmConsistent.pre_siteConsistent` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Arm.WholeArmConsistent`). Source docstring: Full original delivery prefix: SELECT continuation, trunk, and outgoing arm, with the same source selection and prospective fork throughout. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/WholeArmConsistent.lean#L691

import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Arm.WholeArmConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind NativeFrame SourcePiece StringMove DelayRun HandoffTarget WordVersion OutExit EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr wLift0)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt len tdnOff)

open Tile.Construction.Arm.Passes (passPieces passNext Adv liftPieces outPieces)

open Tile.Construction.Arm.Trajectory (ShortPair OrderedPair)

noncomputable section

open Tile.Blocks

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State}
  {alpha : (code.system hcode).State}

variable {cert : LineageCertificate code hcode hseed G alpha}
  {x : Position 2} {u : TileType 2 (GluePort code.Label)}

theorem pre_siteConsistent
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3) (fork : EntryRef) :
    Tile.Construction.Progress.ColoredOneStep.SiteConsistent
      (Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork) := by sorry

end

end WholeArmConsistent

end Arm

end Construction

end Tile
