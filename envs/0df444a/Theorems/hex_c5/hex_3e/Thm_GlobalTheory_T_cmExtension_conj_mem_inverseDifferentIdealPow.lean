-- Prove2me | Theorems.hex_c5.hex_3e.Thm_GlobalTheory_T_cmExtension_conj_mem_inverseDifferentIdealPow
-- name    : GlobalTheory.T.cmExtension_conj_mem_inverseDifferentIdealPow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:18:50.955956+00:00
-- url     : https://prove2.me/theorems/c53e9349-0905-516d-b4cc-263e7f42260e
-- title:
--   T: cm Extension conj mem inverse Different Ideal Pow
-- statement:
--   The T construction uses the cm Extension conj mem inverse Different Ideal Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CmExtensionConjMemInverseDifferentIdealPowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CmExtensionConjMemInverseDifferentIdealPowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmExtensionConjMemInverseDifferentIdealPow
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_c6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmExtensionConjMemInverseDifferentIdealPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cmExtension_conj_mem_inverseDifferentIdealPow : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (j : ℕ) (x : E), x ∈ dInv E j → σ x ∈ dInv E j := by sorry
