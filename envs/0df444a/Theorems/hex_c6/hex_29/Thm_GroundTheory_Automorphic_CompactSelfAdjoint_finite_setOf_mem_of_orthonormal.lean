-- Prove2me | Theorems.hex_c6.hex_29.Thm_GroundTheory_Automorphic_CompactSelfAdjoint_finite_setOf_mem_of_orthonormal
-- name    : GroundTheory.Automorphic.CompactSelfAdjoint.finite_setOf_mem_of_orthonormal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T23:28:42.265053+00:00
-- url     : https://prove2.me/theorems/c629429d-b5a5-48e1-b279-6d137d94c514
-- title:
--   Compact Self Adjoint: finite set Of mem of orthonormal
-- statement:
--   The Compact Self Adjoint construction uses the finite set Of mem of orthonormal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactSelfAdjoint.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactSelfAdjoint.lean#L13-L19

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.CompactSelfAdjoint
open Module End Submodule Filter Topology
open scoped InnerProductSpace ComplexConjugate
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

theorem GroundTheory.Automorphic.CompactSelfAdjoint.finite_setOf_mem_of_orthonormal {ι : Type*} {v : ι → E} (hv : Orthonormal 𝕜 v)
    (W : Submodule 𝕜 E) [FiniteDimensional 𝕜 W] : {i | v i ∈ W}.Finite := by sorry
