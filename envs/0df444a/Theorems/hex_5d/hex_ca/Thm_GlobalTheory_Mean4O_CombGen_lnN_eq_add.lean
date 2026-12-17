-- Prove2me | Theorems.hex_5d.hex_ca.Thm_GlobalTheory_Mean4O_CombGen_lnN_eq_add
-- name    : GlobalTheory.Mean4O.CombGen.lnN_eq_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:26:55.296579+00:00
-- url     : https://prove2.me/theorems/5dca39aa-0e6c-5e0a-9a85-e8e09bc87efc
-- title:
--   Comb Gen: ln N eq add
-- statement:
--   The Comb Gen construction uses the ln N eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogAdelicMetricDivisorRelation.lean#L48-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogAdelicMetricDivisorRelation.lean#L48-L62

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGram
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAdelicMetricDivisorRelation
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.Mean4O.CombGen.lnN_eq_add {Δ : Y.Dv} {m : C.Met Y σ Δ} {f : Y.Fn} {z : Pts Y σ} (hp : PosAt m z)
    (hf : Δ.GeneratesAt (under z) f) :
    lnN m f z = lnN m (genAt Δ (under z)) z + Real.log ‖ratVal (f * (genAt Δ (under z))⁻¹) z‖ := by sorry
