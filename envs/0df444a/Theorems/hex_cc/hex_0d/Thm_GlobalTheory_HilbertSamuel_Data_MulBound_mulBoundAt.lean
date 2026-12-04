-- Prove2me | Theorems.hex_cc.hex_0d.Thm_GlobalTheory_HilbertSamuel_Data_MulBound_mulBoundAt
-- name    : GlobalTheory.HilbertSamuel.Data.MulBound.mulBoundAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:16:33.979024+00:00
-- url     : https://prove2.me/theorems/cc0df3c2-73db-5091-a5bd-93190f09ad5c
-- title:
--   Mul Bound: mul Bound At
-- statement:
--   The Mul Bound construction uses the mul Bound At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtOfNotIsReal.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtOfNotIsReal.lean#L84-L85

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_16.hex_16.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountUpSt
import Definitions.hex_9f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtOfNotIsReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.ChowHt GlobalTheory.HermTools
open GlobalTheory GlobalTheory.HilbertSamuel
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.HilbertSamuel.Data
variable {X : Data F} {β : (F →+* ℂ) → ℝ}

theorem GlobalTheory.HilbertSamuel.Data.MulBound.mulBoundAt [IsTotallyComplex F] (h : X.MulBound β) (σ : F →+* ℂ) : X.MulBoundAt σ (β σ) := by sorry
