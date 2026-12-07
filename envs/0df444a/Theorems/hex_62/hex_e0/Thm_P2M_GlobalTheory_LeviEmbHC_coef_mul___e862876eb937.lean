-- Prove2me | Theorems.hex_62.hex_e0.Thm_P2M_GlobalTheory_LeviEmbHC_coef_mul___e862876eb937
-- name    : P2M_GlobalTheory_LeviEmbHC_coef_mul___e862876eb937
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:35:54.777675+00:00
-- url     : https://prove2.me/theorems/62e08992-ef3d-5cef-b40d-8d853830ac24
-- title:
--   P2 M Global Theory Levi Emb HC coef mul   e862876eb937: P2 M Global Theory Levi Emb HC coef mul   e862876eb937
-- statement:
--   The P2 M Global Theory Levi Emb HC coef mul   e862876eb937 construction uses the P2 M Global Theory Levi Emb HC coef mul   e862876eb937 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingHyperbolicSecond.lean#L97-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingHyperbolicSecond.lean#L97-L101

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
import Definitions.hex_9d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicSecond
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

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

theorem P2M_GlobalTheory_LeviEmbHC_coef_mul___e862876eb937 (hRF : R * frame H = 1) : R.submatrix mid id * H.ι = 1 := by sorry

alias «GlobalTheory».«LeviEmbHC».«coef_mul_ι» := P2M_GlobalTheory_LeviEmbHC_coef_mul___e862876eb937
