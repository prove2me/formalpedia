-- Prove2me | Theorems.hex_5c.hex_1b.Thm_P2M_GlobalTheory_LocM_CommonMod_genMap___a91fc37e2f93
-- name    : P2M_GlobalTheory_LocM_CommonMod_genMap___a91fc37e2f93
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:41:53.825779+00:00
-- url     : https://prove2.me/theorems/5c1b56fc-8c79-541f-93f1-091be8e6e0bd
-- title:
--   P2 M Global Theory Loc M Common Mod gen Map   a91fc37e2f93: P2 M Global Theory Loc M Common Mod gen Map   a91fc37e2f93
-- statement:
--   The P2 M Global Theory Loc M Common Mod gen Map   a91fc37e2f93 construction uses the P2 M Global Theory Loc M Common Mod gen Map   a91fc37e2f93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsCommonModOfIsDiag.lean#L137-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsCommonModOfIsDiag.lean#L137-L138

import Mathlib
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_1a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransitionUniqueAndPoints
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_64.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIsoOfIsProperOfExistsUniqueFieldPointOfIsInteg
import Definitions.hex_79.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsTrans
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingHomExtValuationSubring
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CorrespondenceDiagonalStatement
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.LocM.MapComp
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.CommonMod
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem P2M_GlobalTheory_LocM_CommonMod_genMap___a91fc37e2f93 {M Z : Mdl Y i₀} (f : M.X ⟶ Z.X) : genMap f ≫ Z.genO.ι = M.genO.ι ≫ f := by sorry

alias «GlobalTheory».«LocM».«CommonMod».«genMap_ι» := P2M_GlobalTheory_LocM_CommonMod_genMap___a91fc37e2f93
