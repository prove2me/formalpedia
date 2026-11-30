-- Prove2me | Theorems.hex_90.hex_00.Thm_GlobalTheory_FixBound_formGroupToPadicPointsDegreeOne_fst_entry_eq_factor
-- name    : GlobalTheory.FixBound.formGroupToPadicPointsDegreeOne_fst_entry_eq_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:07:23.491267+00:00
-- url     : https://prove2.me/theorems/90003609-99c5-5302-861b-3449f6da93e8
-- title:
--   Fix Bound: form Group To Padic Points Degree One fst entry eq factor
-- statement:
--   The Fix Bound construction uses the form Group To Padic Points Degree One fst entry eq factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L143-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L143-L149

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatProductFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FixBound
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.FixBound.formGroupToPadicPointsDegreeOne_fst_entry_eq_factor (G : HTGroup p) (β : G.Cˣ) (y : grp G β) :
    ((((toP1 G β y).1 : GL (Fin 1) (Qr p 1)) : Matrix (Fin 1) (Fin 1) (Qr p 1)).map
      (algebraMap (Qr p 1) (PadicAlgCl p))) 0 0 = algebraMap ℚ (PadicAlgCl p) (((y : G.Cˣ × ℚˣ).2 : ℚˣ) : ℚ) := by sorry
