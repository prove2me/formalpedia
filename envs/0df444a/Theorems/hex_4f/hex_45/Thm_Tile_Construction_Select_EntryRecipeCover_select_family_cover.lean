-- Prove2me | Theorems.hex_4f.hex_45.Thm_Tile_Construction_Select_EntryRecipeCover_select_family_cover
-- name    : Tile.Construction.Select.EntryRecipeCover.select_family_cover
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:07:44.125524+00:00
-- url     : https://prove2.me/theorems/4f455a9e-3ea5-5e35-8292-ef09ea22aa21
-- title:
--   Lemma select_family_cover (Select.EntryRecipeCover)
-- statement:
--   Auxiliary lemma `Tile.Construction.Select.EntryRecipeCover.select_family_cover` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Select.EntryRecipeCover`). Source docstring: The complete SELECT family in the original EntryRecipeCover binders. The source role is recovered from the actual stage and entry proofs. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/EntryRecipeCover.lean#L144

import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Select.EntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length=1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem select_family_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (entry : IsEntry reg.source) (data : SelectStage)
    (hstage : stage reg.source=some (.select data))
    (i : Fin (needs hcode hseed (.select data)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.select data)
      ((needs hcode hseed (.select data)).get i)) := by sorry

end

end EntryRecipeCover

end Select

end Construction

end Tile
