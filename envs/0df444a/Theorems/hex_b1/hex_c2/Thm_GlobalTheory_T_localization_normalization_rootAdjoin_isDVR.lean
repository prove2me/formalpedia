-- Prove2me | Theorems.hex_b1.hex_c2.Thm_GlobalTheory_T_localization_normalization_rootAdjoin_isDVR
-- name    : GlobalTheory.T.localization_normalization_rootAdjoin_isDVR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:08:47.163855+00:00
-- url     : https://prove2.me/theorems/b1c2cd5f-266e-41c3-aadd-8ac107bbbbd2
-- title:
--   T: localization normalization root Adjoin is DVR
-- statement:
--   The T construction uses the localization normalization root Adjoin is DVR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationNormalizationRootAdjoinIsDVRStatement.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationNormalizationRootAdjoinIsDVRStatement.lean#L9-L15

import Mathlib
import Definitions.hex_5f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationNormalizationRootAdjoinIsDVR
import Mathlib
import Definitions.hex_a2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapIntegralClosureTensorEq
import Definitions.hex_14.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationNormalizationRootAdjoinIsDVRStatement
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

theorem GlobalTheory.T.localization_normalization_rootAdjoin_isDVR : ∀ (S K L : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra S K] [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (π : S) (e : ℕ) (D : Type) [CommRing D] [Algebra S D],
    Nonempty (D ≃ₐ[S] AdjoinRoot (Polynomial.X ^ e - Polynomial.C π)) → Irreducible π → IsUnit (e : S) →
    ∀ [IsDomain D] [IsDiscreteValuationRing D] (Q : Ideal (integralClosure D (TensorProduct S D L))) [Q.IsMaximal],
    ∃ _ : IsDomain (Localization.AtPrime Q), IsDiscreteValuationRing (Localization.AtPrime Q) := by sorry
