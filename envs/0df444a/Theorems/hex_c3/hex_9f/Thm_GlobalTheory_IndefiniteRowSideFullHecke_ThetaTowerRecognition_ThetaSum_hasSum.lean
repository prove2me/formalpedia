-- Prove2me | Theorems.hex_c3.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaTowerRecognition_ThetaSum_hasSum
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition.ThetaSum.hasSum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:48:40.355281+00:00
-- url     : https://prove2.me/theorems/c39f035d-376c-5e34-92fe-fb42673d5dab
-- title:
--   Theta Sum: has Sum
-- statement:
--   The Theta Sum construction uses the has Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/ThetaTowerRecognition.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/ThetaTowerRecognition.lean#L26-L30

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Ex
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {C : Type} [NormedField C] [Algebra (FractionRing R) C]
  {N : NumD C}

theorem GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition.ThetaSum.hasSum {ν : NumOf D C N} {m : ℕ} {p : QkPt D C (m ^ 2)} {v : C} (h : ThetaSum ν m p v)
    {q : N.QT (m ^ 2)} (hq : ν.QPt p q) : Summable (N.txT m q) ∧ N.tx m q = v := by sorry
