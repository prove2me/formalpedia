-- Prove2me | Theorems.hex_95.hex_e6.Thm_Tile_Construction_Passes_Tdm_LabelDir_base_dir
-- name    : Tile.Construction.Passes.Tdm.LabelDir.base_dir
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:54:58.028012+00:00
-- url     : https://prove2.me/theorems/95e6ac45-1145-4c70-8ce5-9529658f08d2
-- title:
--   Lemma base_dir (Passes.Tdm.LabelDir)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdm.LabelDir.base_dir` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdm.LabelDir`). Source docstring: Non-shear against non-shear. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/LabelDir.lean#L82

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG tag entsN)

open Tile.Construction.Passes.Tdm.StationRef (spellM strTileM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr NS)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem base_dir {jm jm' : Pass} {μ μ' : Mode} {γ γ' : GLab} (hγ : CanonN γ = true)
    (hγ' : CanonN γ' = true) (hs : NSN γ = true) (hs' : NSN γ' = true)
    (h : (spellGM jm μ γ).toList = (spellGM jm' μ' γ').toList) :
    setP (castP jm) γ = setP (castP jm') γ' ∧ μ = μ' := by sorry

end LabelDir

end Tdm

end Passes

end Construction

end Tile
