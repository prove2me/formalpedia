-- Prove2me | Theorems.hex_b4.hex_a0.Thm_GlobalTheory_ConjLoss_bound_one
-- name    : GlobalTheory.ConjLoss.bound_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:25:29.887116+00:00
-- url     : https://prove2.me/theorems/b4a0adb9-a692-57c2-80a0-bb995615ba48
-- title:
--   Conj Loss: bound one
-- statement:
--   The Conj Loss construction uses the bound one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPadicLogLe.lean#L128-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPadicLogLe.lean#L128-L265

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OneLeLetterBlockLength
import Definitions.hex_12.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicLogLe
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
open GlobalTheory GlobalTheory.ConjLoss

theorem GlobalTheory.ConjLoss.bound_one {D : D7} {L : SizeData₂ D} {X : ErrX D} {K : Formalism.MainNotions.G.Consts} {c : ErrC} (hE : L.EDef X K c)
    (hc : c.dig = 3) (P : ParameterChoice' D L) (hS : SizesAt L) (hx : 2 ≤ L.sc.x) (u : D.what₂.Word) (j : ℕ)
    (hj : j ∈ SizeData₂.lifts D) (C₂ : ℝ) (h2 : FactDGam D C₂) (S : Finset D.what₂.places.Pl)
    (hSp : ∀ w ∈ S, D.what₂.places.resChar w ≠ D.host.d ∧ D.what₂.places.resChar w ≠ (D.mem u).A.T ∧
      D.what₂.places.resChar w ∉ L.gTypes ∧ G.IsResidueClassZero D (D.what₂.places.resChar w) ∧
      G.hP D (D.what₂.places.resChar w) = 0) :
    ∑ w ∈ S, |SizeData₂.sz w (L.E u j w)| ≤ 2 * (|C₂| + 9 * (1 / L.sc.eps + 1)) * L.B0 := by sorry
