-- Prove2me | Theorems.hex_5a.hex_21.Thm_GlobalTheory_HolDict_ShortVec_exists_emb_large
-- name    : GlobalTheory.HolDict.ShortVec.exists_emb_large
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:30:38.175607+00:00
-- url     : https://prove2.me/theorems/5a21778c-1aed-54a1-8f81-19f4ecb6fe22
-- title:
--   Short Vec: exists emb large
-- statement:
--   The Short Vec construction uses the exists emb large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientHeightLowerBoundShortIsotropicVector.lean#L79-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientHeightLowerBoundShortIsotropicVector.lean#L79-L104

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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
variable (F : Type) [Field F] [NumberField F]
variable {F}
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {m : ℕ}

theorem GlobalTheory.HolDict.ShortVec.exists_emb_large (b : Module.Basis (Fin m) F E) :
    ∃ d : ℕ, 0 < d ∧ ∀ (x : E) (e : ℕ), 0 < e → x ≠ 0 →
      (∀ l, (e : Af F) * (Algebra.TensorProduct.basis (Af F) b).repr ((1 : Af F) ⊗ₜ[F] x) l ∈ intRing F) →
      ∃ σ : E →+* ℂ, 1 ≤ (d * e : ℝ) * ‖σ x‖ := by sorry
