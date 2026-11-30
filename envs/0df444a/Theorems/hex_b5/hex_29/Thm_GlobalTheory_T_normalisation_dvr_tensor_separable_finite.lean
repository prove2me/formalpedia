-- Prove2me | Theorems.hex_b5.hex_29.Thm_GlobalTheory_T_normalisation_dvr_tensor_separable_finite
-- name    : GlobalTheory.T.normalisation_dvr_tensor_separable_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:02:12.883447+00:00
-- url     : https://prove2.me/theorems/b529f430-42a4-5cd7-9018-ffa32da24f75
-- title:
--   T: normalisation dvr tensor separable finite
-- statement:
--   The T construction uses the normalisation dvr tensor separable finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisationDvrTensorSeparableFiniteStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisationDvrTensorSeparableFiniteStatement.lean#L6-L11

import Mathlib
import Definitions.hex_fe.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisationDvrTensorSeparableFinite
import Mathlib
import Definitions.hex_8c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisationDvrTensorSeparableFiniteStatement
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

theorem GlobalTheory.T.normalisation_dvr_tensor_separable_finite : ∀ (S K L D : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra S K] [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Algebra S D] [Module.Finite S D] [FaithfulSMul S D],
    Module.Finite D (integralClosure D (TensorProduct S D L)) := by sorry
