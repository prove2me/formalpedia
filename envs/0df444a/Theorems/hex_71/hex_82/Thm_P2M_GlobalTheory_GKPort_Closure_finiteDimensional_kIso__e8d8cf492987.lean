-- Prove2me | Theorems.hex_71.hex_82.Thm_P2M_GlobalTheory_GKPort_Closure_finiteDimensional_kIso__e8d8cf492987
-- name    : P2M_GlobalTheory_GKPort_Closure_finiteDimensional_kIso__e8d8cf492987
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:57:55.648991+00:00
-- url     : https://prove2.me/theorems/71827977-fd1d-58a4-adb3-fdaf1a9cfb2b
-- title:
--   P2 M Global Theory GKPort Closure finite Dimensional k Iso  e8d8cf492987: P2 M Global Theory GKPort Closure finite Dimensional k Iso  e8d8cf492987
-- statement:
--   The P2 M Global Theory GKPort Closure finite Dimensional k Iso  e8d8cf492987 construction uses the P2 M Global Theory GKPort Closure finite Dimensional k Iso  e8d8cf492987 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfinitesimalEquivalenceUnitaryGroupPQ.lean#L506-L522
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfinitesimalEquivalenceUnitaryGroupPQ.lean#L506-L522

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIrrKSubOfIsKTypeOf
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsAdmissibleSubOfFiniteDimensional
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectors
import Definitions.hex_b2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectors
import Definitions.hex_9d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsUnitaryRepStableConjSkewAdjoint
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_4a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitesimalEquivalenceUnitaryGroupPQ
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.GKPort GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
variable [CompleteSpace H]

theorem P2M_GlobalTheory_GKPort_Closure_finiteDimensional_kIso__e8d8cf492987 (hU : IsURepOn (UJset ε) ρ) (hI : IsIrredOn (UJset ε) ρ) (Λ : Fin n → ℝ) :
    FiniteDimensional ℂ (GlobalTheory.KFinDual.kIso ε ρ Λ) := by sorry

alias «GlobalTheory».«GKPort».«Closure».«finiteDimensional_kIso'» := P2M_GlobalTheory_GKPort_Closure_finiteDimensional_kIso__e8d8cf492987
