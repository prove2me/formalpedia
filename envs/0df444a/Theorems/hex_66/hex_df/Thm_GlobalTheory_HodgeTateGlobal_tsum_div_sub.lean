-- Prove2me | Theorems.hex_66.hex_df.Thm_GlobalTheory_HodgeTateGlobal_tsum_div_sub
-- name    : GlobalTheory.HodgeTateGlobal.tsum_div_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:28:48.081273+00:00
-- url     : https://prove2.me/theorems/66df6e77-6ee1-5c4d-9803-4e9c1406de53
-- title:
--   Hodge Tate Global: tsum div sub
-- statement:
--   The Hodge Tate Global construction uses the tsum div sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L253-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L253-L259

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_2f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbCompEq
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbeddingStatement
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer
open Formalism.BasicNotions.DivX (md)
open GlobalTheory GlobalTheory.HodgeTateGlobal

theorem GlobalTheory.HodgeTateGlobal.tsum_div_sub (a b : ℕ → ℝ) (u v c e : ℝ) (p k : ℕ) (h : ∀ n, a n / c = b n) (h' : u / c = v) :
    ((∑' n : ℕ, ((p : ℝ) ^ ((n + 1) * k))⁻¹ * a n) - u / e) / c =
      (∑' n : ℕ, ((p : ℝ) ^ k)⁻¹ ^ (n + 1) * b n) - v / e := by sorry
