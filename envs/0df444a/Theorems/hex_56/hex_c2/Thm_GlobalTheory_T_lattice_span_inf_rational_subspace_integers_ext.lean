-- Prove2me | Theorems.hex_56.hex_c2.Thm_GlobalTheory_T_lattice_span_inf_rational_subspace_integers_ext
-- name    : GlobalTheory.T.lattice_span_inf_rational_subspace_integers_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:31:14.446945+00:00
-- url     : https://prove2.me/theorems/56c254a4-58d7-4119-b87d-7b37d7be8034
-- title:
--   T: lattice span inf rational subspace integers ext
-- statement:
--   The T construction uses the lattice span inf rational subspace integers ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSpanInfRationalSubspaceIntegersExtStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSpanInfRationalSubspaceIntegersExtStatement.lean#L6-L7

import Mathlib
import Definitions.hex_54.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanInfRationalSubspaceIntegersExt
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentIdealSmulMemSpanRational
import Definitions.hex_60.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanInfRationalSubspaceIntegersExtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lattice_span_inf_rational_subspace_integers_ext : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (n : ℕ) (M : Submodule (𝓞 K) (Fin n → K)) (W : Submodule K (Fin n → K)), Submodule.span (𝓞 L) ((fun x i => algebraMap K L (x i)) '' (M : Set (Fin n → K))) ⊓ (Submodule.span L ((fun x i => algebraMap K L (x i)) '' (W : Set (Fin n → K)))).restrictScalars (𝓞 L) = Submodule.span (𝓞 L) ((fun x i => algebraMap K L (x i)) '' ((M ⊓ W.restrictScalars (𝓞 K) : Submodule (𝓞 K) (Fin n → K)) : Set (Fin n → K))) := by sorry
