-- Prove2me | Theorems.hex_83.hex_12.Thm_GlobalTheory_IndNonzero_continuous_apply_of_isURepOn
-- name    : GlobalTheory.IndNonzero.continuous_apply_of_isURepOn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:10:32.186532+00:00
-- url     : https://prove2.me/theorems/8312f110-253c-575c-b1b1-cb8a6fa5615c
-- title:
--   Ind Nonzero: continuous apply of is URep On
-- statement:
--   The Ind Nonzero construction uses the continuous apply of is URep On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InducedModuleNontrivial.lean#L33-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InducedModuleNontrivial.lean#L33-L50

import Mathlib
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_64.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProjectionToLeviStatement
import Definitions.hex_af.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousSectionLeviEquivariantStatement
import Definitions.hex_b9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousOfIwasawaContinuousStatement
import Definitions.hex_81.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedFunctionL2PositiveStatement
import Definitions.hex_da.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedModuleNontrivial
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.IndNonzero

theorem GlobalTheory.IndNonzero.continuous_apply_of_isURepOn {n : ℕ} {S : Set (Matrix (Fin n) (Fin n) ℂ)} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {σ : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)}
    (hσ : IsURepOn S σ) {X : Type} [TopologicalSpace X] {mf : X → Matrix (Fin n) (Fin n) ℂ} {wf : X → V}
    (hm : Continuous mf) (hS : ∀ x, mf x ∈ S) (hw : Continuous wf) : Continuous fun x => σ (mf x) (wf x) := by sorry
