-- Prove2me | Theorems.hex_64.hex_f8.Thm_GlobalTheory_T_contragredient_matrix_coefficient_continuousOn_unitary
-- name    : GlobalTheory.T.contragredient_matrix_coefficient_continuousOn_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:44:35.97271+00:00
-- url     : https://prove2.me/theorems/64f81623-40b0-5289-9573-e99e5e2c42ea
-- title:
--   T: contragredient matrix coefficient continuous On unitary
-- statement:
--   The T construction uses the contragredient matrix coefficient continuous On unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientMatrixCoefficientContinuousOnUnitaStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientMatrixCoefficientContinuousOnUnitaStatement.lean#L11-L12

import Mathlib
import Definitions.hex_54.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientMatrixCoefficientContinuousOnUnita
import Mathlib
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_c4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientMatrixCoefficientContinuousOnUnitaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.contragredient_matrix_coefficient_continuousOn_unitary : ∀ (D : D7) (V : HSp D) (θ : InfFam D) (c : CoefA V), IsInfFam θ → c.Is → ∀ (τ : D.what₂.Tau) (f : Module.Dual ℂ c.W) (v : c.W), ContinuousOn (fun g => f (c.ρ (atTau θ V τ g)⁻¹ v)) (Formalism.QuantumDeterminants.UH (gramAt D V τ)) := by sorry
