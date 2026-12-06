-- Prove2me | Theorems.hex_86.hex_85.Thm_Tile_Construction_Intake_OwnReceiverPreApart_receiver_pre_apart
-- name    : Tile.Construction.Intake.OwnReceiverPreApart.receiver_pre_apart
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:28:28.993282+00:00
-- url     : https://prove2.me/theorems/868503ec-5541-487c-b643-f20702f168cd
-- title:
--   Lemma receiver_pre_apart (Intake.OwnReceiverPreApart)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.OwnReceiverPreApart.receiver_pre_apart` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.OwnReceiverPreApart`). Source docstring: **AMB-O, receiver sources.** No old occurrence registered as a receiver role of the source block sits on a site of the delivery prefix `pre sel bay fork`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/OwnReceiverPreApart.lean#L35

import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnReceiverPreApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseEntry

open Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Progress.CaseClaimNoEntry (IsRetCd)

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

theorem receiver_pre_apart (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef) :
    ∀ a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork, ∀ o :
        cert.history.NonseedOccurrence,
      ∀ (c : ReceiverContext code) (r : ReceiverRole hcode hseed c),
      (cert.ancestry.registration o).source = .receiver c r →
      (cert.ancestry.registration o).source.owner = sel.root.word.sender →
      (cert.history.placement o).position = a.1 → False := by sorry

end OwnReceiverPreApart

end Intake

end Construction

end Tile
