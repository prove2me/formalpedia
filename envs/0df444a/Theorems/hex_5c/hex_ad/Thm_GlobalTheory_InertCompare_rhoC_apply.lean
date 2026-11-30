-- Prove2me | Theorems.hex_5c.hex_ad.Thm_GlobalTheory_InertCompare_rhoC_apply
-- name    : GlobalTheory.InertCompare.rhoC_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:42:44.129074+00:00
-- url     : https://prove2.me/theorems/5cad78e6-2a6c-5f3c-a3bd-4b9babe5e1fe
-- title:
--   Inert Compare: rho C apply
-- statement:
--   The Inert Compare construction uses the rho C apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TauPlBijective.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TauPlBijective.lean#L33-L34

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_aa.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ShapeDegreeParity
import Definitions.hex_eb.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TeichmullerFactorisation
import Definitions.hex_d3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TauPlBijective
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric Classical
open GlobalTheory GlobalTheory.InertCompare
variable (D : D7) {l : ℕ} [Fact l.Prime] (lam : Qbar →+* ℂ_[l])

theorem GlobalTheory.InertCompare.rhoC_apply (τ : D.what₂.Tau) (x : D.host.E) :
    rhoC D lam τ x = lamC lam (embT D τ (D.host.conj x)) := by sorry
