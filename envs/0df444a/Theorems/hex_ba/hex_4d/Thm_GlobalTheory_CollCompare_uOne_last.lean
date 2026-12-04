-- Prove2me | Theorems.hex_ba.hex_4d.Thm_GlobalTheory_CollCompare_uOne_last
-- name    : GlobalTheory.CollCompare.uOne_last
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:48:22.063393+00:00
-- url     : https://prove2.me/theorems/ba4de6e3-5713-5d79-9cad-f87ae0ab2adf
-- title:
--   Coll Compare: u One last
-- statement:
--   The Coll Compare construction uses the u One last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CollisionTypingsCompare.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CollisionTypingsCompare.lean#L20-L26

import Mathlib
import Definitions.hex_9a.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_VanishingGramTermsBoundParams
import Definitions.hex_aa.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_WordData
import Definitions.hex_2a.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ResidEvFree
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
import Definitions.hex_cf.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CollisionTypingsCompare
import Theorems.hex_4c.hex_bf.Thm_Formalism_MainNotions_BridgeLemma_uOne_last
import Theorems.hex_63.hex_34.Thm_Formalism_MainNotions_S_uOne_last

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2
open GlobalTheory GlobalTheory.CollCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Deg GlobalTheory.IndefiniteRowSideFullHecke.WordCollisionBound

theorem GlobalTheory.CollCompare.uOne_last (D : D7) (u w : D.what₂.Word) (τ : D.what₂.Tau) : uOne D w τ D.R.k = uOne D u τ D.R.k := by sorry
