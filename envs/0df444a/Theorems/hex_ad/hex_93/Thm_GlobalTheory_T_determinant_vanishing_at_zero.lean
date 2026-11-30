-- Prove2me | Theorems.hex_ad.hex_93.Thm_GlobalTheory_T_determinant_vanishing_at_zero
-- name    : GlobalTheory.T.determinant_vanishing_at_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:29:15.079131+00:00
-- url     : https://prove2.me/theorems/ad9353a7-d529-58e2-a198-a143b621ac0c
-- title:
--   T: determinant vanishing at zero
-- statement:
--   The T construction uses the determinant vanishing at zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantVanishingAtZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantVanishingAtZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b6.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantVanishingAtZero
import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_dd.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantVanishingAtZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.determinant_vanishing_at_zero : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.DetEqv.VanishAt k 0 := by sorry
