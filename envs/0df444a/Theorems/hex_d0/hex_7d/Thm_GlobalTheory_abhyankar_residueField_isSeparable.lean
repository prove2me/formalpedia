-- Prove2me | Theorems.hex_d0.hex_7d.Thm_GlobalTheory_abhyankar_residueField_isSeparable
-- name    : GlobalTheory.abhyankar_residueField_isSeparable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:27:54.175051+00:00
-- url     : https://prove2.me/theorems/d07de0fa-e36d-54b0-9c92-9b90a6e3a58c
-- title:
--   Global Theory: abhyankar residue Field is Separable
-- statement:
--   The Global Theory construction uses the abhyankar residue Field is Separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarResidueFieldIsSeparable.lean#L55-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarResidueFieldIsSeparable.lean#L55-L220

import Mathlib
import Definitions.hex_a2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapIntegralClosureTensorEq
import Definitions.hex_72.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerEqPowRamificationIdxMulUnitIntegralClStatement
import Definitions.hex_f7.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrExistsUnitPowEqMulUniformizerStatement
import Definitions.hex_5e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAevalValuationDvrStatement
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerResidueMemAdjoinUnitStatement
import Definitions.hex_14.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationNormalizationRootAdjoinIsDVRStatement
import Definitions.hex_88.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureTensorLocalizationInjectiveStatement
import Definitions.hex_ec.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisationMulEqAevalRootStatement
import Definitions.hex_e5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarResidueFieldIsSeparable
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
open GlobalTheory

theorem GlobalTheory.abhyankar_residueField_isSeparable : ∀ (S K L : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra S K] [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (π : S) (e : ℕ) (D : Type) [CommRing D] [Algebra S D],
    Nonempty (D ≃ₐ[S] AdjoinRoot (Polynomial.X ^ e - Polynomial.C π)) → Irreducible π → IsUnit (e : S) →
    (∀ P : Ideal (integralClosure S L), P.IsMaximal → P.ramificationIdx S ∣ e) →
    (∀ P : Ideal (integralClosure S L), P.IsMaximal → ∀ [P.LiesOver (maximalIdeal S)],
      Algebra.IsSeparable (S ⧸ maximalIdeal S) (integralClosure S L ⧸ P)) →
    ∀ [IsDomain D] [IsDiscreteValuationRing D] (Q : Ideal (integralClosure D (TensorProduct S D L))) [Q.IsMaximal],
    ∀ [Q.LiesOver (maximalIdeal D)],
    Algebra.IsSeparable (D ⧸ maximalIdeal D) (integralClosure D (TensorProduct S D L) ⧸ Q) := by sorry
