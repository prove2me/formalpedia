-- Prove2me | Theorems.hex_82.hex_98.Thm_GlobalTheory_T_abhyankar_dvr_of_isSeparable_alt
-- name    : GlobalTheory.T.abhyankar_dvr_of_isSeparable_alt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:50:35.98025+00:00
-- url     : https://prove2.me/theorems/82988ae8-eb27-5f7c-9c94-ff359b13fc1f
-- title:
--   T: abhyankar dvr of is Separable alt
-- statement:
--   The T construction uses the abhyankar dvr of is Separable alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarDvrOfIsSeparableStatement.lean#L6-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarDvrOfIsSeparableStatement.lean#L6-L14

import Mathlib
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarDvrOfIsSeparable
import Mathlib
import Definitions.hex_d2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarDvrOfIsSeparableStatement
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

theorem GlobalTheory.T.abhyankar_dvr_of_isSeparable_alt : ∀ (S K L : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra S K] [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (π : S) (e : ℕ) (D : Type) [CommRing D] [Algebra S D],
    Nonempty (D ≃ₐ[S] AdjoinRoot (Polynomial.X ^ e - Polynomial.C π)) → Irreducible π → IsUnit (e : S) →
    (∀ P : Ideal (integralClosure S L), P.IsMaximal → P.ramificationIdx S ∣ e) →
    (∀ P : Ideal (integralClosure S L), P.IsMaximal → ∀ [P.LiesOver (maximalIdeal S)],
      Algebra.IsSeparable (S ⧸ maximalIdeal S) (integralClosure S L ⧸ P)) →
    Algebra.Etale D (integralClosure D (TensorProduct S D L)) := by sorry
