-- Prove2me | Theorems.hex_be.hex_8f.Thm_GlobalTheory_Mean4O_CombGen_val_mkAt
-- name    : GlobalTheory.Mean4O.CombGen.val_mkAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:23:52.604523+00:00
-- url     : https://prove2.me/theorems/be8fd810-651c-53e5-8a2c-ecdb8dfbf198
-- title:
--   Comb Gen: val mk At
-- statement:
--   The Comb Gen construction uses the val mk At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogAdelicMetricDivisorRelation.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogAdelicMetricDivisorRelation.lean#L32-L32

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

theorem GlobalTheory.Mean4O.CombGen.val_mkAt {x : Y.X} (a : Y.Fn) (ha : UnitAt x a) : (((mkAt a ha : unitsAt x) : Y.Fnˣ) : Y.Fn) = a := by sorry
