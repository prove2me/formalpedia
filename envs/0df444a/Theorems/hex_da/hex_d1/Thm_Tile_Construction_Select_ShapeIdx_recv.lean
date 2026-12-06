-- Prove2me | Theorems.hex_da.hex_d1.Thm_Tile_Construction_Select_ShapeIdx_recv
-- name    : Tile.Construction.Select.ShapeIdx.recv
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:09:37.687403+00:00
-- url     : https://prove2.me/theorems/dad126ef-1143-4823-8839-31fc09ac4288
-- title:
--   Lemma recv (Select.ShapeIdx)
-- statement:
--   Auxiliary lemma `Tile.Construction.Select.ShapeIdx.recv` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Select.ShapeIdx`). Source docstring: **Receivers of a non-boundary glued face.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/ShapeIdx.lean#L110

import Definitions.hex_06.hex_77.Def_Tile_Construction_Select_ShapeFacts_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeIdx

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

open Tile.Construction.Select.ShapeFacts (shapes boundary after cls recvOK recvAll launchAll commitAll)

theorem recv (i : Fin 4) {bb bp : Bool} {j : ℕ} {y : Slot} {f : Direction 3} {c : ℕ}
    {A : List Sel}
    (hy : ((Tile.Construction.Family.Select.evenData i).slots bb bp)[j]? = some y)
    (hf : y.2.1.face f = some (c, A)) (hnb : boundary bb j f = false)
    {bb' bp' : Bool} {j' : ℕ} {z : Slot}
    (hz : ((Tile.Construction.Family.Select.evenData i).slots bb' bp')[j']? = some z)
    (hc : cls z.2.1 f.opposite = some (canon c)) :
    z.1 = Tile.ATAM.nbr y.1 f ∧
      (after bb' j' = true → after bb j = true ∨ (bb = false ∧ j = 8) ∨
        (j = 4 ∧ bb' = true ∧ j' = 5)) ∧
      (z.2.1.face f.opposite).map Prod.snd = some A ∧
      ((1 ≤ j' ∧ (((Tile.Construction.Family.Select.evenData i).slots bb' bp')[j' - 1]?).map
          Prod.fst = some y.1 ∧
          (A = [Sel.t] → Sel.s ∉ z.2.1.sels)) ∨
        (1 ≤ j ∧ (((Tile.Construction.Family.Select.evenData i).slots bb bp)[j - 1]?).map Prod.fst =
            some z.1)) := by sorry

end ShapeIdx

end Select

end Construction

end Tile
