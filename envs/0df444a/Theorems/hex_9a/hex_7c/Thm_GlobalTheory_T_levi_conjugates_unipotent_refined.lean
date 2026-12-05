-- Prove2me | Theorems.hex_9a.hex_7c.Thm_GlobalTheory_T_levi_conjugates_unipotent_refined
-- name    : GlobalTheory.T.levi_conjugates_unipotent_refined
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:37:28.833307+00:00
-- url     : https://prove2.me/theorems/9a7cfe90-35f8-5ce7-b95b-5c88d6527656
-- title:
--   T: levi conjugates unipotent refined
-- statement:
--   The T construction uses the levi conjugates unipotent refined property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviConjugatesUnipotentRefinedStatement.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviConjugatesUnipotentRefinedStatement.lean#L20-L21

import Mathlib
import Definitions.hex_13.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviConjugatesUnipotentRefined
import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_d0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrOfNotMem
import Definitions.hex_81.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviConjugatesUnipotentRefinedStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.levi_conjugates_unipotent_refined : ∀ {n a b : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a} {W' : Flag n b} {β : Fin b → Fin a} {p : Fin (a + 1) → Fin (b + 1)}, IsIsoFlag ε j W → IsIsoFlag ε (fun _ => 1) W' → (∀ i, W' (p i) = W i) → W' (Fin.last b) = W (Fin.last a) → (∀ l i, β l = i ↔ p i.castSucc ≤ l.castSucc ∧ l.castSucc < p i.succ) → ∀ m ∈ flagM ε W, ∀ u ∈ flagN ε W, m * u * m⁻¹ ∈ flagN ε W' := by sorry
