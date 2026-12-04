-- Prove2me | Theorems.hex_c6.hex_0c.Thm_GlobalTheory_LeviDense_analytic_exp
-- name    : GlobalTheory.LeviDense.analytic_exp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:08:50.963415+00:00
-- url     : https://prove2.me/theorems/c60cb4b8-2b4d-56e1-a75c-40701dd850b0
-- title:
--   Levi Dense: analytic exp
-- statement:
--   The Levi Dense construction uses the analytic exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviSubmoduleDense.lean#L75-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviSubmoduleDense.lean#L75-L93

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleUnitaryAdmissible
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteCoefficientsAnalytic
import Definitions.hex_40.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviModulusOneLinearReductiveExpMulExpStatement
import Definitions.hex_5c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviSubmoduleDense
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_17.hex_1a.Thm_GlobalTheory_Published_AnalyticOnUJ_analytic_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.LinRed
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.LeviDense
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.LeviDense.analytic_exp {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {f : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hf : AnalyticOnGroup G f) {X : Matrix (Fin n) (Fin n) ℂ} (hX : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ G) :
    AnalyticOnNhd ℝ (fun t : ℝ => f (NormedSpace.exp (t • X))) Set.univ := by sorry
