-- Prove2me | Theorems.hex_b7.hex_34.Thm_GlobalTheory_Mem_DivModel_subLat_good
-- name    : GlobalTheory.Mem.DivModel.subLat_good
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:49:52.961224+00:00
-- url     : https://prove2.me/theorems/b7348d51-acc6-5764-b319-733bb7c97878
-- title:
--   Div Model: sub Lat good
-- statement:
--   The Div Model construction uses the sub Lat good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L258-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L258-L277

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

theorem GlobalTheory.Mem.DivModel.subLat_good (A : HLat K) (hA : A.Good) (S : Submodule K A.V) (X) (hX : ∀ v, IsUnit (X v).det) :
    (subLat A S X).Good := by sorry
