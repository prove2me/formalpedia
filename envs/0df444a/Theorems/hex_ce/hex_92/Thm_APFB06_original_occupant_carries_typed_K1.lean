-- Prove2me | Theorems.hex_ce.hex_92.Thm_APFB06_original_occupant_carries_typed_K1
-- name    : APFB06.original_occupant_carries_typed_K1
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-02T03:31:11.083952+00:00
-- url     : https://prove2.me/theorems/ce927e12-0d90-5754-bc3c-68fe17adb61b
-- title:
--   The finite record score of an original occupant
-- statement:
--   Under the B06 occupant-score clauses, one actual occupant has a whole protocol in its original joint class that draws the entire carried family and is admitted from an original raw input. Its calibrated bill is the context price times its number of kept records and fits the context budget. For every finite, injectively indexed selection of tested distinctions in that family, the shared-record score on this protocol gives a symmetric, nondegenerate bilinear form with a faithful nonnegative diagonal. It agrees with the table on the individual marks. With identity exchange its orientation form is zero and its ledger form is the table form. A protocol drawing exactly the selected family gives the same score.
-- source:
--   Foundation Inputs 2026-11-28.1, SHA256 4ef699503e98598357e5f143f7d0022e40121941678b9cd24052d47010709f80. OriginalOccupantK1.original_occupant_carries_typed_K1, November 21 recorded_state_execution/lean source SHA256 c0a4ca3af6b9200f117f36a53ec1fa43cf3dad5869641a20a62082c47d3922e2. The source’s finite-score conclusion is preserved under the co-chosen drawing and record-price clauses of certified B06. Paper 5 Supplement v7.33, finite bilinear score, lines 353–391.

import Definitions.hex_50.hex_97.Def_APFB06_OccupantScoreClauses
import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open APFOccupantScore APFOccupantScore.APFPaper1.Source APFOccupantScore.APFLoFAshby.RecordKernel APFOccupantScore.APFPaper5.K1 APFPaper1.Continuation APFB01 APFB06
set_option autoImplicit false
variable {Context : Type*} {Frag : Context → Context → Type*}
variable {Raw R Record : Context → Type*} [∀ g, DecidableEq (Record g)]
variable (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
variable (resource : (g : Context) → WordFrom Frag g → R g)
variable (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
variable (D : (g : Context) →
  Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
variable [∀ g, DecidableEq (Task (Cont step resource calibration C g) (D g))]
variable (protocols : (g : Context) → Set (WordFrom Frag g))
variable (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
  Set {p // p ∈ protocols g})
variable (actualJoint :
  Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
variable (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
variable (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
  Task (Cont step resource calibration C g) (D g) → Prop)
variable (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
  Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
variable (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop)
variable (epsilon : Context → ℝ)
variable (hB06 : OccupantScoreClauses step resource calibration C D protocols J
  actualJoint keptFrag sufficient usesToRealize tested epsilon)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
include hB06

theorem APFB06.original_occupant_carries_typed_K1 :
    ∃ o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g),
      o ∈ actualJoint ∧ o.2.carried.Nonempty ∧
      originalCost (J o.1) (fun p : {p // p ∈ protocols o.1} => resource o.1 p.val)
        (calibration o.1) o.2.carried ≤ (C o.1 : ENNReal) ∧
      ∃ p : {p // p ∈ protocols o.1}, p ∈ J o.1 o.2.carried ∧
        let kept := fun q : {q // q ∈ protocols o.1} =>
          keptByFragments keptFrag o.1 q.val.2
        let maintained := fun q => (↑(kept q) : Set (Record o.1))
        (∃ x : Raw o.1, Cont step resource calibration C o.1 x p.val) ∧
        DrawsExactly maintained (sufficient o.1) (usesToRealize o.1) (tested o.1) p o.2.carried ∧
        EveryPartDrawnAlone maintained (sufficient o.1) (usesToRealize o.1)
          (tested o.1) o.2.carried ∧
        0 < epsilon o.1 ∧
        calibration o.1 (resource o.1 p.val) ≤ C o.1 ∧
        (calibration o.1 (resource o.1 p.val) : ℝ) =
          epsilon o.1 * ((kept p).card : ℝ) ∧
        ∀ dist : ι → Task (Cont step resource calibration C o.1) (D o.1),
          Function.Injective dist → (∀ i, dist i ∈ o.2.carried) →
          (∀ i, tested o.1 (dist i)) →
          let G := scopedScore (kept p) (fun _ => epsilon o.1) maintained
            (sufficient o.1) (usesToRealize o.1) dist
          (∀ i j : ι, G i j = G j i) ∧
          Linearizes G markClass markClass (tableForm G) ∧
          IsBilinear (tableForm G) ∧
          IsNondegenerate (tableForm G) ∧
          FaithfulNonnegDiagonal (tableForm G) (LinearEquiv.refl ℝ (ι → ℝ)) ∧
          (∀ x y : ι → ℝ,
            orientationForm (tableForm G) (LinearEquiv.refl ℝ (ι → ℝ)) x y = 0) ∧
          (∀ x y : ι → ℝ,
            ledgerForm (tableForm G) (LinearEquiv.refl ℝ (ι → ℝ)) x y =
              tableForm G x y) ∧
          ∃ q : {q // q ∈ protocols o.1},
            DrawsExactly maintained (sufficient o.1) (usesToRealize o.1)
              (tested o.1) q (Finset.univ.image dist) ∧
            (↑(kept q) : Set (Record o.1)) =
              sourceNeeds maintained (sufficient o.1) (usesToRealize o.1)
                (Finset.univ.image dist) ∧
            scopedScore (kept p) (fun _ => epsilon o.1) maintained
              (sufficient o.1) (usesToRealize o.1) dist =
            scopedScore (kept q) (fun _ => epsilon o.1) maintained
              (sufficient o.1) (usesToRealize o.1) dist := by sorry
