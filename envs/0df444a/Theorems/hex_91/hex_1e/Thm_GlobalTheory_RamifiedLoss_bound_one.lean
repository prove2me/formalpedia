-- Prove2me | Theorems.hex_91.hex_1e.Thm_GlobalTheory_RamifiedLoss_bound_one
-- name    : GlobalTheory.RamifiedLoss.bound_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:34:02.279822+00:00
-- url     : https://prove2.me/theorems/911e5d35-7f14-5a7b-8485-78712377d108
-- title:
--   Ramified Loss: bound one
-- statement:
--   The Ramified Loss construction uses the bound one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamifiedTau1NeRamifiedTau2.lean#L277-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamifiedTau1NeRamifiedTau2.lean#L277-L355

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
import Theorems.hex_49.hex_7b.Thm_GlobalTheory_TypeLoss_bound_one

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

theorem GlobalTheory.RamifiedLoss.bound_one {X : ErrX D} {K : Formalism.MainNotions.G.Consts} {c : ErrC} (hE : L.EDef X K c) (h : SizesAt L) (P : ParameterChoice' D L)
    (hx : 2 ≤ L.sc.x) (C : ℝ) (hC : FactDGam D C) (u : D.what₂.Word) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) :
    ∑ w ∈ L.supp.filter (fun w => D.what₂.places.resChar w = D.host.d ∧ D.what₂.places.resChar w ≠ (D.mem u).A.T ∧
      D.what₂.places.resChar w ∉ L.gTypes), |SizeData₂.sz w (L.E u j w)| ≤ (2 * |C| + 4) * L.B0 := by sorry
