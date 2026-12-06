-- Prove2me | Theorems.hex_ba.hex_69.Thm_GlobalTheory_LatDetDeg_form_smul_left
-- name    : GlobalTheory.LatDetDeg.form_smul_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:55:07.043039+00:00
-- url     : https://prove2.me/theorems/ba691789-bc49-585e-bceb-460d39606eb6
-- title:
--   Lat Det Deg: form smul left
-- statement:
--   The Lat Det Deg construction uses the form smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeDeterminantLineTwoHermitianLattices.lean#L175-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeDeterminantLineTwoHermitianLattices.lean#L175-L177

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_c0.hex_d2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LcvBasis
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatDetDeg
open NumberField IsDedekindDomain Module Formalism.BasicNotions GlobalTheory.FlatLine
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.LatDetDeg.form_smul_left (h : ReciprocityTheory.GeometryOfNumbersTheory.HermFam K (Fin n → K)) (σ : K →+* ℂ) (c : K) (x y : Fin n → K) :
    h.form σ (c • x) y = starRingEnd ℂ (σ c) * h.form σ x y := by sorry
