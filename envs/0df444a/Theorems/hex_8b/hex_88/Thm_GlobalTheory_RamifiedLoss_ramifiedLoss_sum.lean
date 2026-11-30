-- Prove2me | Theorems.hex_8b.hex_88.Thm_GlobalTheory_RamifiedLoss_ramifiedLoss_sum
-- name    : GlobalTheory.RamifiedLoss.ramifiedLoss_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:54.706761+00:00
-- url     : https://prove2.me/theorems/8b88d364-1230-53b3-b3bf-343ee6abe74f
-- title:
--   Ramified Loss: ramified Loss sum
-- statement:
--   The Ramified Loss construction uses the ramified Loss sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamifiedTau1NeRamifiedTau2.lean#L357-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamifiedTau1NeRamifiedTau2.lean#L357-L361

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_ae.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedTau1NeRamifiedTau2
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.RamifiedLoss
open Formalism.MainNotions.G GlobalTheory.HCEntries GlobalTheory.FockDegreeGap
variable {D : D7} {L : SizeData₂ D}

theorem GlobalTheory.RamifiedLoss.ramifiedLoss_sum : ∀ {eps : ℝ} (Fm : FamP eps), 0 < eps → eps < 1 / 52 → DGamSize Fm → ∃ C x0 : ℝ, ∀ x, x0 ≤ x → ∀ hx : Fm.x1 < x, ∀ i : Fm.Ix x, ∀ u, ∀ j ∈ SizeData₂.lifts (Fm.D x i), ∑ w ∈ (Fm.L x i).supp.filter (fun w => (Fm.D x i).what₂.places.resChar w = (Fm.D x i).host.d ∧ (Fm.D x i).what₂.places.resChar w ≠ ((Fm.D x i).mem u).A.T ∧ (Fm.D x i).what₂.places.resChar w ∉ (Fm.L x i).gTypes), |SizeData₂.sz w ((Fm.L x i).E u j w)| ≤ C * (Fm.L x i).B0 := by sorry
