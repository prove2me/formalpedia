-- Prove2me | Theorems.hex_a5.hex_2d.Thm_GlobalTheory_T_galoisAction_finitarySheafSection_locallyConstant
-- name    : GlobalTheory.T.galoisAction_finitarySheafSection_locallyConstant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:39:21.920158+00:00
-- url     : https://prove2.me/theorems/a52d7d02-8960-5343-9a99-4cbda6ac4cb1
-- title:
--   T: galois Action finitary Sheaf Section locally Constant
-- statement:
--   The T construction uses the galois Action finitary Sheaf Section locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisActionFinitarySheafSectionLocallyConstantStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisActionFinitarySheafSectionLocallyConstantStatement.lean#L9-L10

import Mathlib
import Definitions.hex_a1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisActionFinitarySheafSectionLocallyConstant
import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantApply
import Definitions.hex_d5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisActionFinitarySheafSectionLocallyConstantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.galoisAction_finitarySheafSection_locallyConstant : ∀ (R : Type) [CommRing R] (F : Shv R), Finitary F → ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (x : Sec F (Spec (CommRingCat.of Ω))), IsLocallyConstant (fun τ : Ω ≃ₐ[K] Ω => Sec.res (Spec.map (CommRingCat.ofHom (τ : Ω →+* Ω))) x) := by sorry
