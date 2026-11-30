-- Prove2me | Theorems.hex_b1.hex_29.Thm_GlobalTheory_GLm_OneDoubleCoset_isClass_mul_comm
-- name    : GlobalTheory.GLm.OneDoubleCoset.isClass_mul_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:56:16.293069+00:00
-- url     : https://prove2.me/theorems/b129c179-9c62-4cd4-a026-1c24ba695f41
-- title:
--   One Double Coset: is Class mul comm
-- statement:
--   The One Double Coset construction uses the is Class mul comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotypicTraceEqOfOneDoubleCoset.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotypicTraceEqOfOneDoubleCoset.lean#L11-L13

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_5b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotypicTraceEqOfOneDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.OneDoubleCoset
variable {G : Type} [Group G] [Fintype G]
omit [Fintype G]

theorem GlobalTheory.GLm.OneDoubleCoset.isClass_mul_comm {φ : G → ℂ} (hφ : IsClass φ) (x y : G) : φ (x * y) = φ (y * x) := by sorry
