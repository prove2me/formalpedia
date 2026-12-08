-- Prove2me | Theorems.hex_4c.hex_86.Thm_GlobalTheory_AscFinInhab_bump_core
-- name    : GlobalTheory.AscFinInhab.bump_core
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:59:12.198384+00:00
-- url     : https://prove2.me/theorems/4c86fb8c-16a7-5dd1-be91-f576b35a8a19
-- title:
--   Asc Fin Inhab: bump core
-- statement:
--   The Asc Fin Inhab construction uses the bump core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousReprSymm.lean#L286-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousReprSymm.lean#L286-L367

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
set_option synthInstance.maxSize 1024

theorem GlobalTheory.AscFinInhab.bump_core {m n : ℕ} (x : Mx D m n) (A' : AddSubgroup (XF D m n)) (ho : IsOpen (A' : Set (XF D m n)))
    (hc : IsCompact (A' : Set (XF D m n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Mx D m n → ℝ, IsBump (fun z => (b z : ℂ)) ∧ b x = 1 ∧ (∀ z, 0 ≤ b z ∧ b z ≤ 1) ∧
      (∀ z, b z ≠ 0 → ‖RCh D m n z - RCh D m n x‖ < ε ∧ FCh D m n z - FCh D m n x ∈ A') ∧
      (∀ u z, RCh D m n u = 0 → FCh D m n u ∈ A' → b (z + u) = b z) := by sorry
