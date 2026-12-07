-- Prove2me | Theorems.hex_ba.hex_8b.Thm_GlobalTheory_ThK_MidJac_isAdmissible_detInd
-- name    : GlobalTheory.ThK.MidJac.isAdmissible_detInd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:00:30.737243+00:00
-- url     : https://prove2.me/theorems/ba8b3ca1-7b7d-53e4-96d5-ee05096e2693
-- title:
--   Mid Jac: is Admissible det Ind
-- statement:
--   The Mid Jac construction uses the is Admissible det Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantInducedIsAdmissible.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantInducedIsAdmissible.lean#L65-L68

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantModulus
import Definitions.hex_9e.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedIsAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.MidJac

theorem GlobalTheory.ThK.MidJac.isAdmissible_detInd : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (x x' : ℕ) (α β : kˣ →* ℂˣ), GlobalTheory.PRep.IsAdmissible (GlobalTheory.ThK.MidJac.detInd x x' α β) := by sorry
