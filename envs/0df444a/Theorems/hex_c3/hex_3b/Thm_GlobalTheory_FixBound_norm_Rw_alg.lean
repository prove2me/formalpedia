-- Prove2me | Theorems.hex_c3.hex_3b.Thm_GlobalTheory_FixBound_norm_Rw_alg
-- name    : GlobalTheory.FixBound.norm_Rw_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:07:22.941153+00:00
-- url     : https://prove2.me/theorems/c33b33cd-9c6c-532e-aca7-ab9f980aacdd
-- title:
--   Fix Bound: norm Rw alg
-- statement:
--   The Fix Bound construction uses the norm Rw alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L191-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L191-L197

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatProductFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.FixBound.norm_Rw_alg (G : HTGroup p) (w : Fin G.m) (q : ℚ) (i j : Fin G.n) :
    ‖Rw G w (algebraMap ℚ G.C q) i j‖ ≤ ‖algebraMap ℚ (PadicAlgCl p) q‖ := by sorry
