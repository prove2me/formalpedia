-- Prove2me | Theorems.hex_84.hex_59.Thm_Tile_Construction_Intake_WholePrefixParents_pre_head_linked_of_bond
-- name    : Tile.Construction.Intake.WholePrefixParents.pre_head_linked_of_bond
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:28:55.805441+00:00
-- url     : https://prove2.me/theorems/8459b3e9-d962-40f5-a48a-394bc9086d40
-- title:
--   Lemma pre_head_linked_of_bond (Intake.WholePrefixParents)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.WholePrefixParents.pre_head_linked_of_bond` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.WholePrefixParents`). Source docstring: The same exact prefix followed by the prospective HEAD has positive parents in the original finite or omega state. No future birth is assumed. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/WholePrefixParents.lean#L110

import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.WholePrefixParents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

open Tile.Construction.Intake.SourceSelection (SourceSelection)

open Tile.Construction.Intake.DeliveryMoves (delivery)

open Tile.Construction.Intake.DeliveryPrefixStock (pre)

open Tile.Construction.Intake.DeliveryLinks (Move Serial Linked)

open Tile.Construction.Passes.Fup.Links (Seam)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha}

theorem pre_head_linked_of_bond (y : Position 2) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : SourceSelection cert (Position.translate e.step y) u)
    (bay : Fin 3)
    (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)=y)
    (fork : EntryRef) (t : TileType 2 (GluePort code.Label))
    (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e) :
    Linked (fun a => G.1 a.1=some a.2)
      (pre sel bay fork ++ [Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length y
        (Tile.Construction.Model.ServiceInstallLayout.receivingSide
            (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay))]) := by sorry

end

end WholePrefixParents

end Intake

end Construction

end Tile
