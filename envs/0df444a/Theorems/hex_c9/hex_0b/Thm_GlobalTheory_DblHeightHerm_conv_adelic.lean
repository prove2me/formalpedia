-- Prove2me | Theorems.hex_c9.hex_0b.Thm_GlobalTheory_DblHeightHerm_conv_adelic
-- name    : GlobalTheory.DblHeightHerm.conv_adelic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:28:06.436687+00:00
-- url     : https://prove2.me/theorems/c90b537e-eb56-5854-89e9-db8c6523eca3
-- title:
--   Dbl Height Herm: conv adelic
-- statement:
--   The Dbl Height Herm construction uses the conv adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingHeightFunctionContinuous.lean#L25-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingHeightFunctionContinuous.lean#L25-L39

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_e4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingStabilizers
import Definitions.hex_71.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingHeightFunctionContinuous
import Theorems.hex_3b.hex_6d.Thm_GlobalTheory_DblHeightInt_conv_adelic
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.ThK.ConeEuler
noncomputable section
open GlobalTheory GlobalTheory.DblHeightHerm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.DblHeightHerm.conv_adelic (hcm : IsCMExt F E σ) {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (hJ : IsHermND σ J)
    {Q : Matrix (Fin (n + n)) (Fin (n + n)) E} (hQ : Q = dblGram finSumFinEquiv J)
    (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L] {a : GL (Fin n) (AF F ⊗[F] E)}
    (ha : IsMajorantFrame σ J a) :
    Conv (HR (AF F) σ J) (HR (AF F) σ Q) (absE F E) ((KAd σ Q L a).map (matHom (AF F) σ Q)) := by sorry
