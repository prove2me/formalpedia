-- Prove2me | Theorems.hex_a0.hex_8d.Thm_GlobalTheory_T_admissible_conj_functional
-- name    : GlobalTheory.T.admissible_conj_functional
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:02:50.695362+00:00
-- url     : https://prove2.me/theorems/a08db8b4-290c-56bf-9aed-ecf01fce6176
-- title:
--   T: admissible conj functional
-- statement:
--   The T construction uses the admissible conj functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleConjFunctionalStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleConjFunctionalStatement.lean#L11-L12

import Mathlib
import Definitions.hex_2d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleConjFunctional
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleConjFunctionalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.admissible_conj_functional : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ], ∀ l ∈ (adeleClass F).adm κ, ∀ l' : ((κ → AF F) → ℂ) →ₗ[ℂ] ℂ, (∀ Φ, l' Φ = starRingEnd ℂ (l (fun x => starRingEnd ℂ (Φ x)))) → l' ∈ (adeleClass F).adm κ := by sorry
