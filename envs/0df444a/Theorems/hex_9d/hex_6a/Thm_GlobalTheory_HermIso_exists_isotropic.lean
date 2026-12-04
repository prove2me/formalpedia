-- Prove2me | Theorems.hex_9d.hex_6a.Thm_GlobalTheory_HermIso_exists_isotropic
-- name    : GlobalTheory.HermIso.exists_isotropic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:53:41.750332+00:00
-- url     : https://prove2.me/theorems/9d6a4625-d503-5d0f-ac65-fa6e67960a28
-- title:
--   Herm Iso: exists isotropic
-- statement:
--   The Herm Iso construction uses the exists isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicVectorHermitianRankGeThreeIndefin.lean#L37-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicVectorHermitianRankGeThreeIndefin.lean#L37-L155

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Definitions.hex_c4.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicVectorHermitianRankGeThreeIndefin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix ComplexConjugate
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
open GlobalTheory GlobalTheory.HermIso

theorem GlobalTheory.HermIso.exists_isotropic : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ (n : ℕ) (Y : Spc F E n) (r s : ℕ), 3 ≤ n → 1 ≤ r → 1 ≤ s →
    Y.IsHerm σ B r s → ∃ x : Fin n → E, x ≠ 0 ∧ form σ Y.J x x = 0 := by sorry
