-- Prove2me | Theorems.hex_c6.hex_f2.Thm_Tile_Construction_FrameZero_ProbeTailOwnBase_base_fibre_mem
-- name    : Tile.Construction.FrameZero.ProbeTailOwnBase.base_fibre_mem
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:28:48.826796+00:00
-- url     : https://prove2.me/theorems/c6f24cb1-ce82-4716-973e-521783f1753e
-- title:
--   Lemma base_fibre_mem (FrameZero.ProbeTailOwnBase)
-- statement:
--   Auxiliary lemma `Tile.Construction.FrameZero.ProbeTailOwnBase.base_fibre_mem` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.FrameZero.ProbeTailOwnBase`). Source docstring: **A frame-zero receiver of a class label in the Z10B source is a PROBE station or reset tile, or a seal tile at the launch label on `zp`.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/ProbeTailOwnBase.lean#L464

import Definitions.hex_47.hex_f7.Def_Tile_Construction_FrameZero_ProbeTailOwnBase
import Definitions.hex_52.hex_2a.Def_Tile_Construction_FrameZero_DropSourceInvariants_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnBase

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Construction.FrameZero.ProbeTailOwnFibre (ClassShaped)

section Q6SER

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

end Q6SER

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

section WorkingReset

open Tile.Construction.Prefix.WorkingReset

end WorkingReset

theorem base_fibre_mem (d : Direction 3) (ℓ : String) (hℓ : P5Cls ℓ)
    (x : PhysicalTile 3 String) (hx : x ∈ Z10BStructural.base.fibre d (some ℓ)) :
    x ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      x ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock ∨
      (x ∈ Tile.Construction.Prefix.SealLN.family.stock ∧ d = zp ∧ ℓ = oddLaunch) := by sorry

end ProbeTailOwnBase

end FrameZero

end Construction

end Tile
