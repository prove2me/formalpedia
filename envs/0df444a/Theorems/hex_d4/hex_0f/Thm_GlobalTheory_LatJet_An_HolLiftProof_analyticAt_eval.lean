-- Prove2me | Theorems.hex_d4.hex_0f.Thm_GlobalTheory_LatJet_An_HolLiftProof_analyticAt_eval
-- name    : GlobalTheory.LatJet.An.HolLiftProof.analyticAt_eval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:17:02.385244+00:00
-- url     : https://prove2.me/theorems/d40f5c4e-4d94-528c-8baa-ead5a3826f4a
-- title:
--   Hol Lift Proof: analytic At eval
-- statement:
--   The Hol Lift Proof construction uses the analytic At eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitOfPiNeZero.lean#L84-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitOfPiNeZero.lean#L84-L91

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_69.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasAlgebraicChartsOfIsStandardSmooth
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOfPiNeZero
import Theorems.hex_0d.hex_9a.Thm_GlobalTheory_AnalyticLineDerivative_analyticAt_eval
import Theorems.hex_5d.hex_11.Thm_GlobalTheory_ThetaRational_analyticAt_eval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
open scoped Topology
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An GlobalTheory.LatJet.An.HolLiftProof

theorem GlobalTheory.LatJet.An.HolLiftProof.analyticAt_eval {I : Type} [Fintype I] (Q : MvPolynomial I ℂ) (x : I → ℂ) :
    AnalyticAt ℂ (fun z ↦ MvPolynomial.eval z Q) x := by sorry
