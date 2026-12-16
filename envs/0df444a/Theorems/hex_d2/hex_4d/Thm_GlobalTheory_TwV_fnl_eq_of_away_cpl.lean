-- Prove2me | Theorems.hex_d2.hex_4d.Thm_GlobalTheory_TwV_fnl_eq_of_away_cpl
-- name    : GlobalTheory.TwV.fnl_eq_of_away_cpl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:43:27.510329+00:00
-- url     : https://prove2.me/theorems/d24d2265-9b2c-53b8-b406-5c9572276c24
-- title:
--   Tw V: fnl eq of away cpl
-- statement:
--   The Tw V construction uses the fnl eq of away cpl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartFunctionalEqOfAgreeBadPlacesAllSteps.lean#L109-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartFunctionalEqOfAgreeBadPlacesAllSteps.lean#L109-L125

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_12.hex_11.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionLatticeVectorLocalMemDualBaseCompletionStatement
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_e0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartFunctionalEqOfAgreeBadPlacesAllSteps
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV Formalism.UG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwV
open Formalism.L2.Forms
set_option maxHeartbeats 2000000
open FnlAwayCpl

theorem GlobalTheory.TwV.fnl_eq_of_away_cpl : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ j (hj : j ≤ D.R.m) β x x₁ p p₁,
    IsPtAd A a j hj β x p → IsPtAd A a j hj β x₁ p₁ →
    (∀ v ∈ plUnder D.host.F (ssRec t u μ), bc (prV (E := D.host.E) v) x₁.1 = bc (prV (E := D.host.E) v) x.1) →
    ∀ P : t.Pr.vT (t.word u), p₁.deco.1.at P.1 = p.deco.1.at P.1 → ∀ y ∈ p.deco.1.at P.1, p₁.deco.1.f P y = p.deco.1.f P y) := by sorry
