-- Prove2me | Theorems.hex_85.hex_fb.Thm_UpperTheory_finite_kernel_powClasses_of_primitive_root
-- name    : UpperTheory.finite_kernel_powClasses_of_primitive_root
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:26.594216+00:00
-- url     : https://prove2.me/theorems/85fbf1b3-eb50-5f68-bcf8-36f81b0fc1f7
-- title:
--   Upper Theory: finite kernel pow Classes of primitive root
-- statement:
--   The Upper Theory construction uses the finite kernel pow Classes of primitive root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FiniteKernelPowClassesOfPrimitiveRoot.lean#L29-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FiniteKernelPowClassesOfPrimitiveRoot.lean#L29-L99

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_4b.hex_bb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteKernelPowClassesOfPrimitiveRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.FunctionField UpperTheory.Et.Sel
open scoped TensorProduct

theorem UpperTheory.finite_kernel_powClasses_of_primitive_root :
    ∀ (K K' : Type) [Field K] [Field K'] [Algebra K K'] [FiniteDimensional K K'] (q : ℕ) [NeZero q], (∃ ζ : K, IsPrimitiveRoot ζ q) → FinCls q {a : Kˣ | ∃ b : K', algebraMap K K' (a : K) = b ^ q} := by sorry
