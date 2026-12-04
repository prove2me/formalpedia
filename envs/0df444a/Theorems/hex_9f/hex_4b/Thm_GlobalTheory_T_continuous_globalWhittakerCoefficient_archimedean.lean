-- Prove2me | Theorems.hex_9f.hex_4b.Thm_GlobalTheory_T_continuous_globalWhittakerCoefficient_archimedean
-- name    : GlobalTheory.T.continuous_globalWhittakerCoefficient_archimedean
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:59:54.473207+00:00
-- url     : https://prove2.me/theorems/9f4badbe-80d9-59cf-afdc-391230a1c3c2
-- title:
--   T: continuous global Whittaker Coefficient archimedean
-- statement:
--   The T construction uses the continuous global Whittaker Coefficient archimedean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousGlobalWhittakerCoefficientArchimedeanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousGlobalWhittakerCoefficientArchimedeanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_33.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousGlobalWhittakerCoefficientArchimedean
import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_d2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousGlobalWhittakerCoefficientArchimedeanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_globalWhittakerCoefficient_archimedean : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (φ : Sm E a), IsAutForm φ → ∀ g h : GA E a, Continuous (fun y : GL (Fin a) (Cinf E) => GlobalTheory.JSW.whit φ.1 (g * infGL E a y * h)) := by sorry
