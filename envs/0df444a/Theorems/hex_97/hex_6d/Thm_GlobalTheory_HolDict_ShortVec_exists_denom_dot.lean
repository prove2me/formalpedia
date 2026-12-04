-- Prove2me | Theorems.hex_97.hex_6d.Thm_GlobalTheory_HolDict_ShortVec_exists_denom_dot
-- name    : GlobalTheory.HolDict.ShortVec.exists_denom_dot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:30:00.346488+00:00
-- url     : https://prove2.me/theorems/976d0adb-c598-5c47-9aa9-63e291f4c343
-- title:
--   Short Vec: exists denom dot
-- statement:
--   The Short Vec construction uses the exists denom dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientHeightLowerBoundShortIsotropicVector.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientHeightLowerBoundShortIsotropicVector.lean#L26-L40

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeight
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.ShortVec
open scoped TensorProduct
variable {F E A : Type} [Field F] [Field E] [Algebra F E] [CommRing A] [Algebra F A] {m : ℕ}

theorem GlobalTheory.HolDict.ShortVec.exists_denom_dot (b : Module.Basis (Fin m) F E) (R : Subring A)
    (hR : ∀ a : A, ∃ d : ℕ, 0 < d ∧ (d : A) * a ∈ R) {n : ℕ} (w : Fin n → A ⊗[F] E) :
    ∃ d : ℕ, 0 < d ∧ ∀ (y : Fin n → A ⊗[F] E) (e : ℕ),
      (∀ j k, (e : A) * (Algebra.TensorProduct.basis A b).repr (y j) k ∈ R) →
      ∀ l, ((d * e : ℕ) : A) * (Algebra.TensorProduct.basis A b).repr (∑ j, y j * w j) l ∈ R := by sorry
