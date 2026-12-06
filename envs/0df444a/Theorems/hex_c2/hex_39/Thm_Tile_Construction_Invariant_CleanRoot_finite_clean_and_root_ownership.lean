-- Prove2me | Theorems.hex_c2.hex_39.Thm_Tile_Construction_Invariant_CleanRoot_finite_clean_and_root_ownership
-- name    : Tile.Construction.Invariant.CleanRoot.finite_clean_and_root_ownership
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T16:59:58.101096+00:00
-- url     : https://prove2.me/theorems/c2396d46-0510-5f25-a01d-6fe15591665a
-- title:
--   Lemma finite_clean_and_root_ownership (Invariant.CleanRoot)
-- statement:
--   Auxiliary lemma `Tile.Construction.Invariant.CleanRoot.finite_clean_and_root_ownership` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Invariant.CleanRoot`). Source docstring: **`I2Open.finite_clean_and_root_ownership`**, exact type, no premise. The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Invariant/CleanRoot.lean#L52

import Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0
import Definitions.hex_f2.hex_53.Def_Tile_Construction_Passes_Out_Word_grp
import Definitions.hex_6f.hex_e1.Def_Tile_Construction_Passes_Lift_LftCodebook
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Invariant.CleanRoot

open Tile.ATAM Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Passes.Cbp.Adm0

theorem finite_clean_and_root_ownership :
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
      BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed := by sorry

end CleanRoot

end Invariant

end Construction

end Tile
