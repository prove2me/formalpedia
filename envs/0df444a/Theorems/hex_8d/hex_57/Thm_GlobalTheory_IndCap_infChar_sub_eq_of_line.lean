-- Prove2me | Theorems.hex_8d.hex_57.Thm_GlobalTheory_IndCap_infChar_sub_eq_of_line
-- name    : GlobalTheory.IndCap.infChar_sub_eq_of_line
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:46:24.125485+00:00
-- url     : https://prove2.me/theorems/8d57163d-8a68-5449-b28d-9e97788561ca
-- title:
--   Ind Cap: inf Char sub eq of line
-- statement:
--   The Ind Cap construction uses the inf Char sub eq of line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InfinitesimalCharacterDifference.lean#L79-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InfinitesimalCharacterDifference.lean#L79-L235

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_f7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightFunctionalCharacterStatement
import Definitions.hex_d8.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CapelliOfGelfandStatement
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectorsStatement
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_82.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedModuleNontrivialStatement
import Definitions.hex_36.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CommonKernelCommutingNilpotentStatement
import Definitions.hex_7b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalInvariantSubspaceStatement
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairChangeOfBasisStatement
import Definitions.hex_1f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairInFirstFlagSpaceStatement
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorusStatement
import Definitions.hex_cc.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KStableSubspaceExponentFunctionalStatement
import Definitions.hex_2a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitesimalCharacterDifference
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
noncomputable section
open GlobalTheory GlobalTheory.IndCap

theorem GlobalTheory.IndCap.infChar_sub_eq_of_line : GlobalTheory.Published.LanglandsClassification → ∀ (n : ℕ) (ε : Fin n → Bool) (I : IndModule ε) (h : 0 < I.a), I.j ⟨0, h⟩ = 1 → ∀ χ : Fin n → ℂ, (∀ (k : ℕ) v, IsKFin ε I.ρ v → ∃ N : ℕ, actU ε I.ρ ((etr (Egl n) (k + 1) - algebraMap ℂ _ (gelfVal χ (k + 1))) ^ N) v = 0) → ∃ i j, i ≠ j ∧ χ i - χ j = I.s ⟨0, h⟩ := by sorry
