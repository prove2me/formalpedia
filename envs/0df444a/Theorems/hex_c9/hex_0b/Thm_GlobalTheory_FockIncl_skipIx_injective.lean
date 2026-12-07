-- Prove2me | Theorems.hex_c9.hex_0b.Thm_GlobalTheory_FockIncl_skipIx_injective
-- name    : GlobalTheory.FockIncl.skipIx_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:42:55.120907+00:00
-- url     : https://prove2.me/theorems/c90bf40d-ffaa-555e-acbd-a4cbba6dcf2c
-- title:
--   Fock Incl: skip Ix injective
-- statement:
--   The Fock Incl construction uses the skip Ix injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensInclInjective.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensInclInjective.lean#L22-L23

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
variable {R S : ℕ}

theorem GlobalTheory.FockIncl.skipIx_injective (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1)) : Function.Injective (skipIx r₀ s₀) := by sorry
