-- Prove2me | Theorems.hex_bb.hex_66.Thm_GlobalTheory_PMon_Ram_isIntegral_integer_iff_norm_le
-- name    : GlobalTheory.PMon.Ram.isIntegral_integer_iff_norm_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:47:33.783036+00:00
-- url     : https://prove2.me/theorems/bb667d80-f8a0-5137-8f19-6de75c85ee22
-- title:
--   Ram: is Integral integer iff norm le
-- statement:
--   The Ram construction uses the is Integral integer iff norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalFieldIntegerIffAlgebraicClosureNorm.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalFieldIntegerIffAlgebraicClosureNorm.lean#L17-L31

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_8c.hex_41.Def_GroundTheory_LocalFields_Examples
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_b1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldIntegerIffAlgebraicClosureNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
noncomputable section
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.isIntegral_integer_iff_norm_le (l : ℕ) [Fact l.Prime] (y : Om l) :
    IsIntegral 𝒪[ℚ_[l]] y ↔ ‖y‖ ≤ 1 := by sorry
