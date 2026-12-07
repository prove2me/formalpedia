-- Prove2me | Theorems.hex_c8.hex_15.Thm_GlobalTheory_FockIncl_tensIncl_injective
-- name    : GlobalTheory.FockIncl.tensIncl_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:44:36.60778+00:00
-- url     : https://prove2.me/theorems/c815267b-aeff-545f-807c-60c571a30115
-- title:
--   Fock Incl: tens Incl injective
-- statement:
--   The Fock Incl construction uses the tens Incl injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensInclInjective.lean#L91-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensInclInjective.lean#L91-L104

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensInclInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.FockIncl
variable (F : Type) [Field F] [NumberField F] (P Q : ℕ) {R S : ℕ}

theorem GlobalTheory.FockIncl.tensIncl_injective (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1)) : Function.Injective (tensIncl F P Q r₀ s₀) := by sorry
