-- Prove2me | Theorems.hex_99.hex_76.Thm_GlobalTheory_FieldSize_sz_adjoin_rootOfUnity
-- name    : GlobalTheory.FieldSize.sz_adjoin_rootOfUnity
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:34:51.080901+00:00
-- url     : https://prove2.me/theorems/997636d8-da75-5daf-be0d-87cdc5560d72
-- title:
--   Field Size: sz adjoin root Of Unity
-- statement:
--   The Field Size construction uses the sz adjoin root Of Unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SzAdjoinRootOfUnity.lean#L11-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SzAdjoinRootOfUnity.lean#L11-L39

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_c3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SzAdjoinRootOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.FieldSize
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors

theorem GlobalTheory.FieldSize.sz_adjoin_rootOfUnity :
    ∀ n : ℕ, 0 < n → Sz ℚ⟮Complex.exp (2 * Real.pi * Complex.I / n)⟯ (Real.log n) (Real.log n) := by sorry
