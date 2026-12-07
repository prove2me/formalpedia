-- Prove2me | Theorems.hex_ca.hex_a4.Thm_GlobalTheory_FinSupp_exists_den_of_trace_int
-- name    : GlobalTheory.FinSupp.exists_den_of_trace_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:34:22.608927+00:00
-- url     : https://prove2.me/theorems/caa43e77-366a-5c8c-b3d1-5a687667bd5e
-- title:
--   Fin Supp: exists den of trace int
-- statement:
--   The Fin Supp construction uses the exists den of trace int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundedDenominatorStandardCharTrivial.lean#L14-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundedDenominatorStandardCharTrivial.lean#L14-L46

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinDiv
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_25.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedDenominatorStandardCharTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.FinSupp

theorem GlobalTheory.FinSupp.exists_den_of_trace_int (F : Type) [Field F] [NumberField F] :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ t : F, (∀ a : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F ((a : F) * t) = m) →
      IsIntegral ℤ ((D : F) * t) := by sorry
