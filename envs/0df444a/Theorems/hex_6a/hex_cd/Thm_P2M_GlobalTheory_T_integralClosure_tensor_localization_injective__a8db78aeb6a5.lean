-- Prove2me | Theorems.hex_6a.hex_cd.Thm_P2M_GlobalTheory_T_integralClosure_tensor_localization_injective__a8db78aeb6a5
-- name    : P2M_GlobalTheory_T_integralClosure_tensor_localization_injective__a8db78aeb6a5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:33:10.959323+00:00
-- url     : https://prove2.me/theorems/6acd574e-bf7b-4478-900b-59bbdcac6477
-- title:
--   P2 M Global Theory T integral Closure tensor localization injective  a8db78aeb6a5: P2 M Global Theory T integral Closure tensor localization injective  a8db78aeb6a5
-- statement:
--   The P2 M Global Theory T integral Closure tensor localization injective  a8db78aeb6a5 construction uses the P2 M Global Theory T integral Closure tensor localization injective  a8db78aeb6a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureTensorLocalizationInjectiveStatement.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureTensorLocalizationInjectiveStatement.lean#L9-L16

import Mathlib
import Definitions.hex_d7.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureTensorLocalizationInjective
import Mathlib
import Definitions.hex_a2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapIntegralClosureTensorEq
import Definitions.hex_88.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureTensorLocalizationInjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_integralClosure_tensor_localization_injective__a8db78aeb6a5 : ∀ (S K L : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra S K] [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (π : S) (e : ℕ) (D : Type) [CommRing D] [Algebra S D],
    Nonempty (D ≃ₐ[S] AdjoinRoot (Polynomial.X ^ e - Polynomial.C π)) → Irreducible π → IsUnit (e : S) →
    ∀ [IsDomain D] [IsDiscreteValuationRing D] (Q : Ideal (integralClosure D (TensorProduct S D L))) [Q.IsMaximal],
    letI := Localization.AtPrime.algebraOfLiesOver (Q.under (integralClosure S L)) Q
    Function.Injective (algebraMap (Localization.AtPrime (Q.under (integralClosure S L))) (Localization.AtPrime Q)) := by sorry

alias «GlobalTheory».«T».«integralClosure_tensor_localization_injective'» := P2M_GlobalTheory_T_integralClosure_tensor_localization_injective__a8db78aeb6a5
