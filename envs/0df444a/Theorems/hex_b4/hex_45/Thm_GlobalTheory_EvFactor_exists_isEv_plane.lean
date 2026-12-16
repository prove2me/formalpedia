-- Prove2me | Theorems.hex_b4.hex_45.Thm_GlobalTheory_EvFactor_exists_isEv_plane
-- name    : GlobalTheory.EvFactor.exists_isEv_plane
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:55:03.126917+00:00
-- url     : https://prove2.me/theorems/b44549e2-ae13-5cba-a6a4-2ccc908eee4c
-- title:
--   Ev Factor: exists is Ev plane
-- statement:
--   The Ev Factor construction uses the exists is Ev plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleSmallerGeometryThetaCompat.lean#L20-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleSmallerGeometryThetaCompat.lean#L20-L113

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestriction
import Definitions.hex_78.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescentStatement
import Definitions.hex_31.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescentModelsStatement
import Definitions.hex_96.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSignatureDropsByPlaneStatement
import Definitions.hex_2d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSmallerGeometryThetaCompat
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EvFactor
open GlobalTheory.ThKMixXEx

theorem GlobalTheory.EvFactor.exists_isEv_plane (hPr : GlobalTheory.FunPr.Hypotheses₂) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) {r s r' s' : ℕ}
    (hB : B.IsGood σ) (hX : X.IsHerm σ B r s) (hW : W.IsSkew σ B r' s') (hM : M.IsGood B.ψ)
    {n₁ : ℕ} {X₁ : Spc F E n₁} (H : Plane E n n₁) {j₀ j₁ : ℕ} (M₁ : Model σ X₁ W) {r₁ s₁ : ℕ}
    (hX₁ : X₁.IsHerm σ B r₁ s₁) (hH : H.IsAdapted σ B X X₁ j₀ j₁) (hM₁ : M₁.IsGood B.ψ) :
    ∃ e, IsEv B M M₁ H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} e := by sorry
