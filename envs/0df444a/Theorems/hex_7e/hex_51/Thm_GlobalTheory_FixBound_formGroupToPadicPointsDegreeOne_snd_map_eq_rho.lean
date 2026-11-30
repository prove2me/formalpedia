-- Prove2me | Theorems.hex_7e.hex_51.Thm_GlobalTheory_FixBound_formGroupToPadicPointsDegreeOne_snd_map_eq_rho
-- name    : GlobalTheory.FixBound.formGroupToPadicPointsDegreeOne_snd_map_eq_rho
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:07:33.339161+00:00
-- url     : https://prove2.me/theorems/7e516ee1-f20c-526e-b8c7-0b509de47a86
-- title:
--   Fix Bound: form Group To Padic Points Degree One snd map eq rho
-- statement:
--   The Fix Bound construction uses the form Group To Padic Points Degree One snd map eq rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L136-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L136-L141

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatProductFormula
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

theorem GlobalTheory.FixBound.formGroupToPadicPointsDegreeOne_snd_map_eq_rho (G : HTGroup p) (β : G.Cˣ) (y : grp G β) (w : Fin G.m) :
    (((toP1 G β y).2 w : GL (Fin G.n) (KQ p (G.Fw w) 1)) : Matrix (Fin G.n) (Fin G.n) (KQ p (G.Fw w) 1)).map
      (mulMap (G.Fw w)) = Rw G w (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) := by sorry
