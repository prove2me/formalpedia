-- Prove2me | Theorems.hex_89.hex_b7.Thm_GlobalTheory_RealInd_Stages_isSplit_of_refine
-- name    : GlobalTheory.RealInd.Stages.isSplit_of_refine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:04:17.846986+00:00
-- url     : https://prove2.me/theorems/89b7807b-a3b2-5f9c-92a3-3d5203e0bf0c
-- title:
--   Stages: is Split of refine
-- statement:
--   The Stages construction uses the is Split of refine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitTorusRefinedFlag.lean#L39-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitTorusRefinedFlag.lean#L39-L64

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_d0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrOfNotMem
import Definitions.hex_3a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitTorusRefinedFlag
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

theorem GlobalTheory.RealInd.Stages.isSplit_of_refine {n a b : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a} {W' : Flag n b}
    {β : Fin b → Fin a} {p : Fin (a + 1) → Fin (b + 1)} (hW : IsIsoFlag ε j W)
    (hW' : IsIsoFlag ε (fun _ => 1) W') (hp : ∀ i, W' (p i) = W i) (hl : W' (Fin.last b) = W (Fin.last a))
    (hβ : ∀ l i, β l = i ↔ p i.castSucc ≤ l.castSucc ∧ l.castSucc < p i.succ) {x : Fin a → ℝ} {t : UJ ε}
    (ht : IsSplit ε W x t) : IsSplit ε W' (x ∘ β) t := by sorry
