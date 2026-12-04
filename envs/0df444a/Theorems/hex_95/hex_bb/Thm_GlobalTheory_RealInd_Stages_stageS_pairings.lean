-- Prove2me | Theorems.hex_95.hex_bb.Thm_GlobalTheory_RealInd_Stages_stageS_pairings
-- name    : GlobalTheory.RealInd.Stages.stageS_pairings
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:01:46.157656+00:00
-- url     : https://prove2.me/theorems/95bb0319-e3b8-509f-ac19-374e13d5c61c
-- title:
--   Stages: stage S pairings
-- statement:
--   The Stages construction uses the stage S pairings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StageParameterPairingShift.lean#L19-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StageParameterPairingShift.lean#L19-L61

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_d0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrOfNotMem
import Definitions.hex_a0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StageParameterPairingShift
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
open GlobalTheory.RealInd.Stages Finset GlobalTheory.FlagMeas Formalism.REAL
open GlobalTheory GlobalTheory.RealInd GlobalTheory.RealInd.Stages

theorem GlobalTheory.RealInd.Stages.stageS_pairings : ∀ {a b : ℕ} (n : ℕ) (j : Fin a → ℕ) (β : Fin b → Fin a) (s : Fin a → ℂ) (y : Fin b → ℝ), (∀ i, 1 ≤ j i) → (∀ i, #{l | β l = i} = j i) → (∀ i, ∑ l with β l = i, rho n (fun _ => 1) l = (j i : ℂ) * rho n j i) → (∀ x : Fin a → ℝ, pairing (fun _ => 1) (stageS j β s y + rho n fun _ => 1) (x ∘ β) = pairing j (s + rho n j) x) ∧ ∀ x : Fin b → ℝ, (∀ i, ∑ l with β l = i, x l = 0) → pairing (fun _ => 1) (stageS j β s y) x = pairing (fun _ => 1) (fun l => Complex.I * y l) x := by sorry
