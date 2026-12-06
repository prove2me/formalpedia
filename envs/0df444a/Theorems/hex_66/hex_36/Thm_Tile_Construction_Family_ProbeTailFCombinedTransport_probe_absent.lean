-- Prove2me | Theorems.hex_66.hex_36.Thm_Tile_Construction_Family_ProbeTailFCombinedTransport_probe_absent
-- name    : Tile.Construction.Family.ProbeTailFCombinedTransport.probe_absent
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T13:45:37.27114+00:00
-- url     : https://prove2.me/theorems/66360809-8f83-5eeb-8cc3-74ee5804201e
-- title:
--   Lemma probe_absent (Family.ProbeTailFCombinedTransport)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.ProbeTailFCombinedTransport.probe_absent` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.ProbeTailFCombinedTransport`). Source docstring: All actual installed F frames exclude each framed PROBE spelling once the five source producers have supplied the combined invariant. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/ProbeTailFCombinedTransport.lean#L46

import Definitions.hex_4f.hex_7f.Def_Tile_Construction_Family_ProbeTailFCombinedTransport
import Definitions.hex_a0.hex_ed.Def_Tile_Construction_Labels_LabelHead_grp
import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailFCombinedTransport

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Construction.FrameZero.ProbeTailOwnClass (HProbe HP5)

open Tile.Construction.Family.ProbeTailChainPrivateClass (chainHeads ChainCls)

open Tile.Construction.Family.ProbeTailFSourceExclusion (SourceOK)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW)

theorem probe_absent
    (hs : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK heads g.1)
    (j k : Fin 4) (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Tile.Construction.Probe.TailOwnPlatform.Absent (.f j)
        (Tile.Construction.Frames.Frozen.label k (Tile.Construction.Prefix.ProbeReader.labelSpell
        l)) := by sorry

end ProbeTailFCombinedTransport

end Family

end Construction

end Tile
