-- Prove2me | Theorems.hex_bb.hex_38.Thm_GlobalTheory_Mean4O_CombGen_logNormAt_mkAt
-- name    : GlobalTheory.Mean4O.CombGen.logNormAt_mkAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:23:49.573575+00:00
-- url     : https://prove2.me/theorems/bb38adeb-353a-5819-a777-9d39b9330688
-- title:
--   Comb Gen: log Norm At mk At
-- statement:
--   The Comb Gen construction uses the log Norm At mk At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogAdelicMetricDivisorRelation.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogAdelicMetricDivisorRelation.lean#L45-L46

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGram
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAdelicMetricDivisorRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CombGen
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F} {σ : F →+* ℂ}

theorem GlobalTheory.Mean4O.CombGen.logNormAt_mkAt (z : Pts Y σ) (a : Y.Fn) (ha : UnitAt (under z) a) :
    logNormAt z (Additive.ofMul (mkAt a ha)) = Real.log ‖ratVal a z‖ := by sorry
