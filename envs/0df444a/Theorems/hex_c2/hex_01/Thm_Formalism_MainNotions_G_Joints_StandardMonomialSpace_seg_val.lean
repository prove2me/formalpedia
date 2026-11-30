-- Prove2me | Theorems.hex_c2.hex_01.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_seg_val
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.seg_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:41:51.646233+00:00
-- url     : https://prove2.me/theorems/c2012b61-7c3f-408c-ab09-19a5c358f87a
-- title:
--   Standard Monomial Space: seg val
-- statement:
--   The Standard Monomial Space construction uses the seg val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L721-L735
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L721-L735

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.seg_val {R : Type} [CommRing R] {n : ℕ} [NeZero n] (A₀ : MvPolynomial (Fin (segN F j) × Fin n) R)
    (i : Fin (segN F j)) :
    valS LZ {y | y ≤ segE F j i} (segRen F j R n A₀) = valS (segLL F j) (pre i.succ) A₀ ∧
    valS LZ {y | y < segE F j i} (segRen F j R n A₀) = valS (segLL F j) (pre i.castSucc) A₀ ∧
    lam1S LZ {y | y ≤ segE F j i} (segRen F j R n A₀) = lam1S (segLL F j) (pre i.succ) A₀ ∧
    lam1S LZ {y | y < segE F j i} (segRen F j R n A₀) = lam1S (segLL F j) (pre i.castSucc) A₀ := by sorry
