-- Prove2me | Theorems.hex_6f.hex_d4.Thm_GlobalTheory_T_exists_lift_algHom_of_etale_punctured
-- name    : GlobalTheory.T.exists_lift_algHom_of_etale_punctured
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:33:56.798425+00:00
-- url     : https://prove2.me/theorems/6fd4208a-f268-4280-b5ea-233d6a74ba41
-- title:
--   T: exists lift alg Hom of etale punctured
-- statement:
--   The T construction uses the exists lift alg Hom of etale punctured property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftHomOfEtalePuncturedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftHomOfEtalePuncturedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_83.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHomOfEtalePunctured
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_2e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHomOfEtalePuncturedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_lift_algHom_of_etale_punctured : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], IsAdicComplete (maximalIdeal R) R → 3 ≤ ringKrullDim R → ∀ f ∈ maximalIdeal R, f ≠ 0 → ∀ (A : Type) [CommRing A] [Algebra R A] [Module.Finite R A], (∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R → Algebra.Etale (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) A)) → ∀ (B : Type) [CommRing B] [Algebra R B] [Module.Finite R B] [Module.Free R B] (φ : A →ₐ[R] B ⧸ (Ideal.span {f}).map (algebraMap R B)), ∃ ψ : A →ₐ[R] B, (Ideal.Quotient.mkₐ R ((Ideal.span {f}).map (algebraMap R B))).comp ψ = φ := by sorry
