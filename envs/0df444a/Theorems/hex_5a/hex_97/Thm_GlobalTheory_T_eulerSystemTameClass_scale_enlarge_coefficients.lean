-- Prove2me | Theorems.hex_5a.hex_97.Thm_GlobalTheory_T_eulerSystemTameClass_scale_enlarge_coefficients
-- name    : GlobalTheory.T.eulerSystemTameClass_scale_enlarge_coefficients
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:32:26.108309+00:00
-- url     : https://prove2.me/theorems/5a970796-a093-50fb-b894-8b844fefd368
-- title:
--   T: euler System Tame Class scale enlarge coefficients
-- statement:
--   The T construction uses the euler System Tame Class scale enlarge coefficients property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EulerSystemTameClassScaleEnlargeCoefficientsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EulerSystemTameClassScaleEnlargeCoefficientsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EulerSystemTameClassScaleEnlargeCoefficients
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_49.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EulerSystemTameClassScaleEnlargeCoefficientsStatement
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eulerSystemTameClass_scale_enlarge_coefficients : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (W : R2 Ω l) (c c' : Coef l) (y : G ℚ Ω → Fin 2 → Qbar l) (n : ℕ) (w : Pl) (ψ : G ℚ Ω →* Multiplicative (ZMod (l ^ n))) (a : Qbar l), c.O ≤ c'.O → a ∈ c'.O → Tame c W y n w ψ → Tame c' W (fun s => a • y s) n w ψ := by sorry
