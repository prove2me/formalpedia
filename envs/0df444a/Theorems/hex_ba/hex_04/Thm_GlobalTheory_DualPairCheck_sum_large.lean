-- Prove2me | Theorems.hex_ba.hex_04.Thm_GlobalTheory_DualPairCheck_sum_large
-- name    : GlobalTheory.DualPairCheck.sum_large
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:30:57.035649+00:00
-- url     : https://prove2.me/theorems/ba046fc4-a2c5-5861-9aa1-c824614727f2
-- title:
--   Dual Pair Check: sum large
-- statement:
--   The Dual Pair Check construction uses the sum large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/StarPurelyImaginaryEqNeg.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/StarPurelyImaginaryEqNeg.lean#L46-L54

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.DualPairCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {A : Type} [CommRing A] {m n : ℕ}

theorem GlobalTheory.DualPairCheck.sum_large (σ : A →+* A) (P : Matrix (Fin m) (Fin m) A) (Q : Matrix (Fin n) (Fin n) A)
    (x y : Matrix (Fin m) (Fin n) A) :
    ∑ i, ∑ j, ∑ k, ∑ l, σ (x i j) * P i k * Q l j * y k l = ((x.map σ)ᵀ * P * y * Q).trace := by sorry
