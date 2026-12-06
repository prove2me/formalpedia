-- Prove2me | Theorems.hex_83.hex_8d.Thm_GlobalTheory_DetEqv_Pairing_nabs_inv
-- name    : GlobalTheory.DetEqv.Pairing.nabs_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:11:18.033007+00:00
-- url     : https://prove2.me/theorems/838d2d17-e331-572f-8301-e7562777b6d6
-- title:
--   Pairing: nabs inv
-- statement:
--   The Pairing construction uses the nabs inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfApplyOne.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfApplyOne.lean#L26-L27

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_8c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeInvLeviEmb
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_1c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericGlLocalComponentExponentLeOne
import Definitions.hex_09.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfApplyOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.PRep
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.Pairing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.DetEqv.Pairing.nabs_inv (t : kˣ) : nabs k t⁻¹ = (nabs k t)⁻¹ := by sorry
