-- Prove2me | Theorems.hex_5e.hex_19.Thm_GlobalTheory_RealInd_Stages_keeps_of_refine
-- name    : GlobalTheory.RealInd.Stages.keeps_of_refine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:04:26.390476+00:00
-- url     : https://prove2.me/theorems/5e195e8d-7985-5406-b5e3-08e30c91f9cf
-- title:
--   Stages: keeps of refine
-- statement:
--   The Stages construction uses the keeps of refine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitTorusRefinedFlag.lean#L19-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitTorusRefinedFlag.lean#L19-L37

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

theorem GlobalTheory.RealInd.Stages.keeps_of_refine {n a b : ℕ} {W : Flag n a} {W' : Flag n b} {β : Fin b → Fin a}
    {p : Fin (a + 1) → Fin (b + 1)} (hW' : Monotone W') (hp : ∀ i, W' (p i) = W i)
    (hl : W' (Fin.last b) = W (Fin.last a))
    (hβ : ∀ l i, β l = i ↔ p i.castSucc ≤ l.castSucc ∧ l.castSucc < p i.succ)
    {g : Matrix (Fin n) (Fin n) ℂ} {c : Fin a → ℂ}
    (hstep : ∀ i : Fin a, ∀ y ∈ W i.succ, g *ᵥ y - c i • y ∈ W i.castSucc)
    (hlast : ∀ y ∈ W (Fin.last a), g *ᵥ y ∈ W (Fin.last a)) :
    ∀ l, ∀ y ∈ W' l, g *ᵥ y ∈ W' l := by sorry
