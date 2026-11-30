-- Prove2me | Theorems.hex_b9.hex_e1.Thm_GlobalTheory_CompletedBasis_coe_intClosure
-- name    : GlobalTheory.CompletedBasis.coe_intClosure
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:25:28.803254+00:00
-- url     : https://prove2.me/theorems/b9e19a23-d90f-5d83-ac26-ae2a8d519e99
-- title:
--   Completed Basis: coe int Closure
-- statement:
--   The Completed Basis construction uses the coe int Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationRingIntClosure.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationRingIntClosure.lean#L37-L37

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_aa.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ShapeDegreeParity
import Definitions.hex_eb.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TeichmullerFactorisation
import Definitions.hex_d3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TauPlBijective
import Definitions.hex_44.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationRingIntClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.InertCompare Classical
open GlobalTheory GlobalTheory.CompletedBasis
variable {l : ℕ} [Fact l.Prime]
variable {K : Type} [Field K] [NumberField K] (ρ : K →+* ℂ_[l])

theorem GlobalTheory.CompletedBasis.coe_intClosure : (intClosure ρ : Set ℂ_[l]) = closure (Set.range fun a : 𝓞 K => ρ (a : K)) := by sorry
