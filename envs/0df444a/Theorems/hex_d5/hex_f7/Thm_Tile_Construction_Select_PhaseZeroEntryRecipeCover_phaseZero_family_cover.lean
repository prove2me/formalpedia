-- Prove2me | Theorems.hex_d5.hex_f7.Thm_Tile_Construction_Select_PhaseZeroEntryRecipeCover_phaseZero_family_cover
-- name    : Tile.Construction.Select.PhaseZeroEntryRecipeCover.phaseZero_family_cover
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:18:11.221793+00:00
-- url     : https://prove2.me/theorems/d5f7c74d-1f3e-4da0-8a60-a38f78e8656b
-- title:
--   Lemma phaseZero_family_cover (Select.PhaseZeroEntryRecipeCover)
-- statement:
--   Auxiliary lemma `Tile.Construction.Select.PhaseZeroEntryRecipeCover.phaseZero_family_cover` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Select.PhaseZeroEntryRecipeCover`). Source docstring: The phase-zero CBP family in the original EntryRecipeCover binders. The existing selected-root hypothesis supplies the prior binding at the actual registered dispatch; no binding is added to the caller contract. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/PhaseZeroEntryRecipeCover.lean#L69

import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Select.PhaseZeroEntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation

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

theorem phaseZero_family_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (selected : ∀ d : Dispatch.Occurrence, reg.source=.dispatch d →
      SelectedRootBindingPrior (prevOf T c hc) d.source.root)
    (root : Dispatch.Root) (phase : Fin (root.content.n+1))
    (zero : phase.val=0)
    (hstage : stage reg.source=some (.dispatch root (.cbp phase)))
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by sorry

end

end PhaseZeroEntryRecipeCover

end Select

end Construction

end Tile
