-- Prove2me | Theorems.hex_5d.hex_5a.Thm_GroundTheory_PAdicHodge_Laurent_weierstrass_preparation
-- name    : GroundTheory.PAdicHodge.Laurent.weierstrass_preparation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:32:18.62198+00:00
-- url     : https://prove2.me/theorems/5d5a46b1-e8d2-5460-b56d-bd4cd1093990
-- title:
--   Laurent: weierstrass preparation
-- statement:
--   The Laurent construction uses the weierstrass preparation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaPreparation.lean#L421-L453
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaPreparation.lean#L421-L453

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent

theorem GroundTheory.PAdicHodge.Laurent.weierstrass_preparation {τ₁ τ₂ : ℝ} {f : ℤ → K} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂)
    (h₁ : ConvergesAt f τ₁) (h₂ : ConvergesAt f τ₂) (hf : f ≠ 0) :
    ∃ P u : ℤ → K, (∀ n, n < lowIndex f τ₁ ∨ highIndex f τ₂ < n → P n = 0) ∧
      ConvergesAt u τ₁ ∧ ConvergesAt u τ₂ ∧ gaussNorm (u - Pi.single 0 1) τ₁ < 1 ∧
      gaussNorm (u - Pi.single 0 1) τ₂ < 1 ∧ f = cmul P u := by sorry
