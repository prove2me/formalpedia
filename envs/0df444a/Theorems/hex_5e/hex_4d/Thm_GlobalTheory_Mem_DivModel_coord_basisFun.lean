-- Prove2me | Theorems.hex_5e.hex_4d.Thm_GlobalTheory_Mem_DivModel_coord_basisFun
-- name    : GlobalTheory.Mem.DivModel.coord_basisFun
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:49:45.617414+00:00
-- url     : https://prove2.me/theorems/5e4de915-e6ad-5e34-96e9-dfd1f69093f1
-- title:
--   Div Model: coord basis Fun
-- statement:
--   The Div Model construction uses the coord basis Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L190-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L190-L192

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivModel
open Formalism.BasicNotions NumberField IsDedekindDomain TensorProduct
variable {K : Type} [Field K] [NumberField K] [StarRing K]
set_option linter.unusedSectionVars false

theorem GlobalTheory.Mem.DivModel.coord_basisFun (e : K →+* ℂ) {W : Type} [AddCommGroup W] [Module ℂ W] {n : ℕ} (c : Fin n → W)
    (i : Fin n) : coord e c (Pi.basisFun K (Fin n) i) = c i := by sorry
