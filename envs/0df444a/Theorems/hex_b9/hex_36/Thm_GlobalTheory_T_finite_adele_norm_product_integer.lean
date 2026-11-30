-- Prove2me | Theorems.hex_b9.hex_36.Thm_GlobalTheory_T_finite_adele_norm_product_integer
-- name    : GlobalTheory.T.finite_adele_norm_product_integer
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:14:52.984472+00:00
-- url     : https://prove2.me/theorems/b936faeb-1b1b-5383-8425-79f606337596
-- title:
--   T: finite adele norm product integer
-- statement:
--   The T construction uses the finite adele norm product integer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleNormProductIntegerStatement.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleNormProductIntegerStatement.lean#L8-L11

import Mathlib
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleNormProductInteger
import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleNormProductIntegerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_adele_norm_product_integer : ∀ (F : Type) [Field F] [NumberField F] (c : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v), (∀ v, c v ≠ 0) → (∀ v, ‖c v‖₊ ≤ 1) →
    (Function.mulSupport fun v => ‖c v‖₊).Finite →
    ∃ m : ℕ, 0 < m ∧ (∏ᶠ v, ‖c v‖₊) = (m : ℝ≥0)⁻¹ ∧ ∀ v, ‖(m : Fv F v)‖₊ ≤ ‖c v‖₊ := by sorry
