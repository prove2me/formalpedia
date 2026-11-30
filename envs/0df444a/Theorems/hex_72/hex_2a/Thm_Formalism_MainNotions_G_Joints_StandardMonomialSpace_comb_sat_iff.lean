-- Prove2me | Theorems.hex_72.hex_2a.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_comb_sat_iff
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.comb_sat_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:48:28.023132+00:00
-- url     : https://prove2.me/theorems/722a4485-ebd4-4701-9e8b-22a669947339
-- title:
--   Standard Monomial Space: comb sat iff
-- statement:
--   The Standard Monomial Space construction uses the comb sat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1969-L1989
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1969-L1989

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.comb_sat_iff [NeZero r] {K : ℕ} [NeZero K] (m : ℤ → ℤ) (th : ℤ → ℝ)
    (nu : Fin (segN F j + 1) → Fin r → ℤ) (ka : Fin (segN F j + 1) → Fin K → ℤ) :
    (∀ e ∈ segL F j m th, e.Sat nu ka) ↔ ∀ i : Fin (segN F j), ¬ F.IsW j (segE F j i) →
      (Even (segE F j i) → ka i.succ 0 + m (segE F j i) ≤ nu i.castSucc (lastIdx r)) ∧
      (¬ Even (segE F j i) → ka i.castSucc 0 + m (segE F j i) ≤ nu i.succ (lastIdx r)) ∧
      th (segE F j i) ≤ ((nu i.castSucc (lastIdx r) : ℤ) : ℝ) := by sorry
