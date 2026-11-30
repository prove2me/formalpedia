-- Prove2me | Theorems.hex_95.hex_ef.Thm_GlobalTheory_DetRootRows_fixed_iff_idF
-- name    : GlobalTheory.DetRootRows.fixed_iff_idF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:49:56.826411+00:00
-- url     : https://prove2.me/theorems/95efd73a-57e5-5008-a08b-7918c3adbebc
-- title:
--   Det Root Rows: fixed iff id F
-- statement:
--   The Det Root Rows construction uses the fixed iff id F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/ExistsBaseRingOfConjugationFixedTensor.lean#L55-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/ExistsBaseRingOfConjugationFixedTensor.lean#L55-L70

import Mathlib
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_39.hex_f9.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ExistsBaseRingOfConjugationFixedTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct
open GlobalTheory GlobalTheory.DetRootRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.DetRootRows.fixed_iff_idF (y : (AE D)ˣ) : cA D (y : AE D) = y ↔ ∃ a, idF D a = y := by sorry
