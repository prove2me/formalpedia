-- Prove2me | Theorems.hex_60.hex_02.Thm_GlobalTheory_FockAlg_Model_vac_monomial
-- name    : GlobalTheory.FockAlg.Model.vac_monomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:21:26.591892+00:00
-- url     : https://prove2.me/theorems/6002a119-061c-52e2-828d-72bddea8b6be
-- title:
--   Model: vac monomial
-- statement:
--   The Model construction uses the vac monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L157-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L157-L160

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b5.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HarmonicAllOfCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.Model
open Formalism.BasicNotions.TH MvPolynomial

theorem GlobalTheory.FockAlg.Model.vac_monomial (α : Ln 1 0 1 0 →₀ ℕ) :
    vac (monomial α 1) = (if α = 0 then (1 : ℂ) else 0) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) : TensorProduct ℂ ℂ ℂ) := by sorry
