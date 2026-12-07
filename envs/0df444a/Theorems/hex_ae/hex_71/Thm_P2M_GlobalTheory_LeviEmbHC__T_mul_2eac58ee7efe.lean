-- Prove2me | Theorems.hex_ae.hex_71.Thm_P2M_GlobalTheory_LeviEmbHC__T_mul_2eac58ee7efe
-- name    : P2M_GlobalTheory_LeviEmbHC__T_mul_2eac58ee7efe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:37:13.338481+00:00
-- url     : https://prove2.me/theorems/ae71355a-e119-5c66-b7a5-2513572bf47b
-- title:
--   P2 M Global Theory Levi Emb HC  T mul 2eac58ee7efe: P2 M Global Theory Levi Emb HC  T mul 2eac58ee7efe
-- statement:
--   The P2 M Global Theory Levi Emb HC  T mul 2eac58ee7efe construction uses the P2 M Global Theory Levi Emb HC  T mul 2eac58ee7efe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingHyperbolicSecond.lean#L132-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingHyperbolicSecond.lean#L132-L153

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
import Definitions.hex_9d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicSecond
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviEmbHC
open Matrix GlobalTheory.DoubledPlaneEmb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n n₁ : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {J₁ : Matrix (Fin n₁) (Fin n₁) E} {H : Plane E n n₁}
  {R : Matrix (Fin (1 + n₁ + 1)) (Fin n) E}
omit [NumberField F] [NumberField E]

theorem P2M_GlobalTheory_LeviEmbHC__T_mul_2eac58ee7efe (hRF : R * frame H = 1) (hFR : frame H * R = 1)
    (horth : ∀ u, form σ J (H.ι *ᵥ u) H.x = 0 ∧ form σ J (H.ι *ᵥ u) H.y = 0)
    (hgram : H.ιᵀ * J * H.ι.map σ = J₁) : H.ιᵀ * J = J₁ * (R.submatrix mid id).map σ := by sorry

alias «GlobalTheory».«LeviEmbHC».«ιT_mul» := P2M_GlobalTheory_LeviEmbHC__T_mul_2eac58ee7efe
