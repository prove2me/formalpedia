-- Prove2me | Theorems.hex_6e.hex_32.Thm_GlobalTheory_T_norm_one_idele_section
-- name    : GlobalTheory.T.norm_one_idele_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:13:20.348509+00:00
-- url     : https://prove2.me/theorems/6e32f96a-9081-5411-aaf8-05bfaec70f2b
-- title:
--   T: norm one idele section
-- statement:
--   The T construction uses the norm one idele section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SingleDotMulVecSingle.lean#L163-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SingleDotMulVecSingle.lean#L163-L246

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_f5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationSplitPlaceSkewHermitianUnitar
import Definitions.hex_c8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceSplitsCompletelyNotMemEmbedding
import Definitions.hex_63.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNormOneIdeles
import Definitions.hex_8d.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SingleDotMulVecSingle
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst
noncomputable section
open GlobalTheory.NormOneIdele.QuasiRefl Matrix

theorem GlobalTheory.T.norm_one_idele_section : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n : ℕ) (V : Spc F E n) (r s : ℕ), B.IsGood σ → V.IsHerm σ B r s → 0 < n →
    ∃ sec : GlobalTheory.NormOneIdele.N1 F E σ →* UA σ V.J, Continuous sec ∧
      (∀ z, (mat (sec z)).det = ((z : (AE F E)ˣ) : AE F E)) ∧
      (∀ z : GlobalTheory.NormOneIdele.N1 F E σ, (∃ e : E, ((z : (AE F E)ˣ) : AE F E) = inclR (F := F) (AF F) e) → sec z ∈ ratU σ V.J) ∧
      (∀ (v : Pl F) (z : GlobalTheory.NormOneIdele.N1 F E σ), At (evFin F v) (((z : (AE F E)ˣ) : AE F E) - 1) → sec z ∈ UAt σ V (evFin F v)) := by sorry
