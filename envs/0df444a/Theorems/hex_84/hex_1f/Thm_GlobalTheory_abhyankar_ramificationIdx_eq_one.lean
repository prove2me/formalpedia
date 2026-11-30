-- Prove2me | Theorems.hex_84.hex_1f.Thm_GlobalTheory_abhyankar_ramificationIdx_eq_one
-- name    : GlobalTheory.abhyankar_ramificationIdx_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:07.786589+00:00
-- url     : https://prove2.me/theorems/841f7214-c35e-565b-811c-2ec7c0325a24
-- title:
--   Global Theory: abhyankar ramification Idx eq one
-- statement:
--   The Global Theory construction uses the abhyankar ramification Idx eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarRamificationIdxEqOne.lean#L75-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarRamificationIdxEqOne.lean#L75-L174

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomAlgebraMap
import Definitions.hex_55.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarRootMemMaximalIdealNonZeroDivisors
import Definitions.hex_72.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerEqPowRamificationIdxMulUnitIntegralClStatement
import Definitions.hex_4e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarExistsLocalKummerElement
import Definitions.hex_85.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarExistsFractionLocalisationNormalisation
import Definitions.hex_3a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealLocalizationEqSpanOfReducedArtinianA
import Definitions.hex_4b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealSpanImageUniformizer
import Definitions.hex_a7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerUnitRadicandQuotientRootIsReduced
import Definitions.hex_c0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingKummerAdjoinRootQuotientRootStatement
import Definitions.hex_3f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarRamificationIdxEqOne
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
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem GlobalTheory.abhyankar_ramificationIdx_eq_one : ∀ (S K L : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra S K] [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (π : S) (e : ℕ) (D : Type) [CommRing D] [Algebra S D],
    Nonempty (D ≃ₐ[S] AdjoinRoot (Polynomial.X ^ e - Polynomial.C π)) → Irreducible π → IsUnit (e : S) →
    (∀ P : Ideal (integralClosure S L), P.IsMaximal → P.ramificationIdx S ∣ e) →
    (∀ P : Ideal (integralClosure S L), P.IsMaximal → ∀ [P.LiesOver (maximalIdeal S)],
      Algebra.IsSeparable (S ⧸ maximalIdeal S) (integralClosure S L ⧸ P)) →
    ∀ [IsDomain D] [IsDiscreteValuationRing D] (Q : Ideal (integralClosure D (TensorProduct S D L))) [Q.IsMaximal],
    Q.ramificationIdx D = 1 := by sorry
