-- Prove2me | Theorems.hex_c9.hex_55.Thm_GlobalTheory_T_finrank_jointWeightSpace_eq_of_charpoly
-- name    : GlobalTheory.T.finrank_jointWeightSpace_eq_of_charpoly
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:23:38.49681+00:00
-- url     : https://prove2.me/theorems/c955a969-429f-5ee7-9b2c-734a12abf2af
-- title:
--   T: finrank joint Weight Space eq of charpoly
-- statement:
--   The T construction uses the finrank joint Weight Space eq of charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankJointWeightSpaceEqOfCharpolyStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankJointWeightSpaceEqOfCharpolyStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d7.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankJointWeightSpaceEqOfCharpoly
import Mathlib
import Definitions.hex_43.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankJointWeightSpaceEqOfCharpolyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_jointWeightSpace_eq_of_charpoly : ∀ (k : Type) [Field k] [IsAlgClosed k] (C : Type) [CommRing C] [Module.Free ℤ C] [Module.Finite ℤ C] (H : Type 1) [AddCommGroup H] [Module k H] [FiniteDimensional k H] (σ : C →+* Module.End k H) (r : ℕ), (∀ c : C, LinearMap.charpoly (σ c) = ((LinearMap.charpoly (LinearMap.mulLeft ℤ c)) ^ r).map (Int.castRingHom k)) → ∀ χ : C →+* k, Module.finrank k ↥(⨅ c : C, (σ c).maxGenEigenspace (χ c)) = r * Module.finrank k ↥(⨅ c : C, (((Algebra.lmul k (k ⊗[ℤ] C)).toRingHom.comp (Algebra.TensorProduct.includeRight : C →ₐ[ℤ] k ⊗[ℤ] C).toRingHom) c).maxGenEigenspace (χ c)) := by sorry
