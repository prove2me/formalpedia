-- Prove2me | Theorems.hex_59.hex_6f.Thm_UpperTheory_exists_real_split_primitive_element_padic_finite_ext
-- name    : UpperTheory.exists_real_split_primitive_element_padic_finite_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:40:29.370603+00:00
-- url     : https://prove2.me/theorems/596f1449-c785-5991-90f7-19a3ad61eb8f
-- title:
--   Upper Theory: exists real split primitive element padic finite ext
-- statement:
--   The Upper Theory construction uses the exists real split primitive element padic finite ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsRealSplitPrimitiveElementPadicFiniteExt.lean#L298-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsRealSplitPrimitiveElementPadicFiniteExt.lean#L298-L365

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_86.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNumberFieldAdjoinEq
import Definitions.hex_bb.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsRealSplitPrimitiveElementPadicFiniteExt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc NumberField
open Polynomial IntermediateField

theorem UpperTheory.exists_real_split_primitive_element_padic_finite_ext :
    ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l), ∃ (β : Om l) (g : Polynomial ℚ), g.Monic ∧ (g.map (algebraMap ℚ ℝ)).Splits ∧ Polynomial.aeval β g = 0 ∧ IntermediateField.adjoin ℚ_[l] {β} = K.1 := by sorry
