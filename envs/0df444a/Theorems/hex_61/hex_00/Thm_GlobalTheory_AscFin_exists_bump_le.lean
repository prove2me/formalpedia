-- Prove2me | Theorems.hex_61.hex_00.Thm_GlobalTheory_AscFin_exists_bump_le
-- name    : GlobalTheory.AscFin.exists_bump_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:58:52.768945+00:00
-- url     : https://prove2.me/theorems/61004a65-41a1-559f-b3dd-8d5d24ccd07a
-- title:
--   Asc Fin: exists bump le
-- statement:
--   The Asc Fin construction uses the exists bump le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousReprSymm.lean#L390-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousReprSymm.lean#L390-L430

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_f9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousReprSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFinInhab
open scoped Classical
open Topology Metric
variable {D : D7}

theorem GlobalTheory.AscFin.exists_bump_le {m n : ℕ} (x : Mx D m n) (A : AddSubgroup (Mx D m n)) (hA : FinLat A) (U : Set (Mx D m n))
    (hU : U ∈ 𝓝 x) :
    ∃ b : Mx D m n → ℝ, IsBump (fun z => (b z : ℂ)) ∧ b x = 1 ∧ (∀ z, 0 ≤ b z ∧ b z ≤ 1) ∧
      (∀ z, b z ≠ 0 → ∃ r : Mx D m n, r.map (finPart D) = 0 ∧ x + r ∈ U ∧ z - (x + r) ∈ A) ∧
      (∀ a ∈ A, ∀ z, b (z + a) = b z) := by sorry
