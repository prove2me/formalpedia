-- Prove2me | Theorems.hex_61.hex_e3.Thm_GlobalTheory_GKLie_gAct_coe
-- name    : GlobalTheory.GKLie.gAct_coe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:51:03.737977+00:00
-- url     : https://prove2.me/theorems/61e37497-89fb-5dab-aec2-7d9782d6b1be
-- title:
--   GKLie: g Act coe
-- statement:
--   The GKLie construction uses the g Act coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DifferentiableAtOrbit.lean#L293-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DifferentiableAtOrbit.lean#L293-L295

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_39.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DRepAddAndBracket
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.GKLie.gAct_coe (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ (kFinVec ε ρ))
    (Y : Matrix (Fin n) (Fin n) ℂ) (v : kFinVec ε ρ) :
    ((gAct hρ hV Y v : kFinVec ε ρ) : H) = PI.DSInfCharCap.dsigC ε ρ Y v := by sorry
