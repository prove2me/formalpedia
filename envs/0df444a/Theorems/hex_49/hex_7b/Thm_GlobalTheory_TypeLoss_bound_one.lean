-- Prove2me | Theorems.hex_49.hex_7b.Thm_GlobalTheory_TypeLoss_bound_one
-- name    : GlobalTheory.TypeLoss.bound_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:43:05.827055+00:00
-- url     : https://prove2.me/theorems/497b196f-1e08-5c2d-899a-0a46aa21a4dc
-- title:
--   Type Loss: bound one
-- statement:
--   The Type Loss construction uses the bound one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHeightOneIdealIffAdditiveValuationPos.lean#L286-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHeightOneIdealIffAdditiveValuationPos.lean#L286-L336

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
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
open GlobalTheory GlobalTheory.TypeLoss
open IsDedekindDomain

theorem GlobalTheory.TypeLoss.bound_one {D : D7} {L : SizeData₂ D} {X : ErrX D} {K : Formalism.MainNotions.G.Consts} {c : ErrC} (hE : L.EDef X K c)
    (P : ParameterChoice' D L) (u : D.what₂.Word) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (i : Fin 2) (C₁ C₂ A : ℝ)
    (h1 : |(∑ τ : D.what₂.Tau, nuAbs D u j τ) - (fockDeg D j : ℝ) - A| ≤ C₁ * D.R.f * L.sc.b)
    (h2 : FactDGam D C₂) :
    |∑ w ∈ L.supp.filter (fun w => D.what₂.places.resChar w = D.host.g i), SizeData₂.sz w (L.E u j w) -
      A * Real.log (D.host.g i)| ≤ (|C₁| * (P.CYL + 1) + 2 * |C₂| + 4 * |c.g| * (P.CYL + 1)) * L.B0 := by sorry
