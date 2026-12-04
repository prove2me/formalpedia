-- Prove2me | Theorems.hex_a8.hex_cc.Thm_GlobalTheory_SmallThetaModules_exists_locP
-- name    : GlobalTheory.SmallThetaModules.exists_locP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:49:40.994482+00:00
-- url     : https://prove2.me/theorems/a8cca499-ccd5-5277-bd1c-e5af9a06f7f7
-- title:
--   Small Theta Modules: exists loc P
-- statement:
--   The Small Theta Modules construction uses the exists loc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotForallNonemptyLocP.lean#L169-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotForallNonemptyLocP.lean#L169-L201

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_1a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaXNonemptyProvisional
import Definitions.hex_64.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotForallNonemptyLocP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.KudlaSiegelWeil
open GlobalTheory GlobalTheory.SmallThetaModules
variable {D : D7} {X : ThetaX D}

theorem GlobalTheory.SmallThetaModules.exists_locP (L : LocW D X) (hL : PureSep L) :
    ∃ P : LocP L, ∀ V V' W α β v,
      (∃ f, IsThetaMap L V W β (β / α) v (P.piRep V V' W α β v) f ∧ f (L.vac V W v) ≠ 0) →
        P.pL V V' W α β v (L.vac V W v) ≠ 0 := by sorry
