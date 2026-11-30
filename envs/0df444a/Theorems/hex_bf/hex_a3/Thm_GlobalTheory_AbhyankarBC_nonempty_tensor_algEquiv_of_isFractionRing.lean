-- Prove2me | Theorems.hex_bf.hex_a3.Thm_GlobalTheory_AbhyankarBC_nonempty_tensor_algEquiv_of_isFractionRing
-- name    : GlobalTheory.AbhyankarBC.nonempty_tensor_algEquiv_of_isFractionRing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:06:39.893016+00:00
-- url     : https://prove2.me/theorems/bfa34128-946c-5a14-a1bc-e5d731dd7986
-- title:
--   Abhyankar BC: nonempty tensor alg Equiv of is Fraction Ring
-- statement:
--   The Abhyankar BC construction uses the nonempty tensor alg Equiv of is Fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarEtaleIntegralClosureRootUniformizer.lean#L7-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarEtaleIntegralClosureRootUniformizer.lean#L7-L24

import Mathlib
import Definitions.hex_d2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarDvrOfIsSeparableStatement
import Definitions.hex_47.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegralClosureTensorOfEtaleOfIsIntegralStatement
import Definitions.hex_de.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarEtaleIntegralClosureRootUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct

theorem GlobalTheory.AbhyankarBC.nonempty_tensor_algEquiv_of_isFractionRing : ∀ (S K L F : Type) [CommRing S] [Field K] [Algebra S K] [IsFractionRing S K] [CommRing L]
    [Algebra K L] [Algebra S L] [IsScalarTower S K L] [CommRing F] [Algebra K F] [Algebra S F]
    [IsScalarTower S K F], Nonempty (F ⊗[S] L ≃ₐ[F] F ⊗[K] L) := by sorry
