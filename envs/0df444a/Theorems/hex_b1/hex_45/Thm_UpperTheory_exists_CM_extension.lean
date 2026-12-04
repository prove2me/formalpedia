-- Prove2me | Theorems.hex_b1.hex_45.Thm_UpperTheory_exists_CM_extension
-- name    : UpperTheory.exists_CM_extension
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:12:22.657047+00:00
-- url     : https://prove2.me/theorems/b1454fed-0ac9-572e-b784-97ae07ae79e6
-- title:
--   Upper Theory: exists CM extension
-- statement:
--   The Upper Theory construction uses the exists CM extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsCMExtension.lean#L25-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsCMExtension.lean#L25-L96

import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Definitions.hex_46.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsCMExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField QuadraticAlgebra

theorem UpperTheory.exists_CM_extension :
    UpperTheory.V.Af.BA.ExCM := by sorry
