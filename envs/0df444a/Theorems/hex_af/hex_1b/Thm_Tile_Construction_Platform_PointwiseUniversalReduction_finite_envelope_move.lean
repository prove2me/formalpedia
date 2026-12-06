-- Prove2me | Theorems.hex_af.hex_1b.Thm_Tile_Construction_Platform_PointwiseUniversalReduction_finite_envelope_move
-- name    : Tile.Construction.Platform.PointwiseUniversalReduction.finite_envelope_move
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T16:16:58.071811+00:00
-- url     : https://prove2.me/theorems/af1bd4ad-7bb4-5009-93ae-7948016effe7
-- title:
--   Lemma finite_envelope_move (Platform.PointwiseUniversalReduction)
-- statement:
--   Auxiliary lemma `Tile.Construction.Platform.PointwiseUniversalReduction.finite_envelope_move` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Platform.PointwiseUniversalReduction`). Source docstring: Stage 9 finite fixed-envelope move, now produced from the same prefix. No additional caller site-consistency or delivery premise remains. The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Platform/PointwiseUniversalReduction.lean#L122

import Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0
import Definitions.hex_f2.hex_53.Def_Tile_Construction_Passes_Out_Word_grp
import Definitions.hex_6f.hex_e1.Def_Tile_Construction_Passes_Lift_LftCodebook
import Definitions.hex_06.hex_c1.Def_Tile_Construction_Platform_Semantics
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Platform.PointwiseUniversalReduction

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Platform.Semantics

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

theorem finite_envelope_move :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed →
      RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
        Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed)
            (code.system hcode) →
      FiniteEnvelopeMoves code hcode hseed := by sorry

end

end PointwiseUniversalReduction

end Platform

end Construction

end Tile
