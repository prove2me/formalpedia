-- Prove2me | Theorems.hex_8c.hex_c2.Thm_GlobalTheory_ThK_DescB_CuspDiff_decay
-- name    : GlobalTheory.ThK.DescB.CuspDiff.decay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:31:01.794507+00:00
-- url     : https://prove2.me/theorems/8cc2f8f1-a4ee-58dd-8de0-fefc2145b333
-- title:
--   Cusp Diff: decay
-- statement:
--   The Cusp Diff construction uses the decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDataOfMemDiffs.lean#L138-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDataOfMemDiffs.lean#L138-L168

import Mathlib
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_7d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftNonvanishing
import Definitions.hex_c5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetSmoothModerateGrowth
import Definitions.hex_6c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftAdaptedInvariance
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLocalGlobalStatement
import Definitions.hex_1d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CtMulLeftUnip
import Definitions.hex_fa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionUnipotentLeviStatement
import Definitions.hex_97.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarFundamentalDomainExistsStatement
import Definitions.hex_e5.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSmallUnitaryStatement
import Definitions.hex_05.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftAdaptedGrowthStatement
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDataOfMemDiffs
import Theorems.hex_be.hex_13.Thm_Formalism_FourierDecayAlt_P_B1_decay
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_18.hex_34.Thm_Formalism_NuclearRankWeightBounds_Top_decay
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay
import Theorems.hex_35.hex_53.Thm_GlobalTheory_SliceOpDecay_decay
import Theorems.hex_ed.hex_c1.Thm_GlobalTheory_TransDecay_decay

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.CuspDiff

theorem GlobalTheory.ThK.DescB.CuspDiff.decay (hK : GlobalTheory.ThK.KP) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W}
    {om' : Rep σ G.V' G.W} (hT : IsTriple B G X om om')
    {d₁ : ℕ} {W₁ : Spc F E d₁} {H' : Plane E (a + a') d₁} {i₀ i₁ : ℕ} (hH : H'.IsAdapted σ B G.W W₁ i₀ i₁) (c : ℂ)
    {Φ : Fn F a (a + a')} (hΦd : Φ ∈ PolData B G.M) {Φ' : Fn F a' (a + a')}
    (hΦ' : Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁)
    (hCT : IsCT H' (fun h => G.M.I om Φ h - c * G.M'.I om' Φ' h) 0) (N : ℕ) :
    ∃ C : ℝ, ∀ h, ‖G.M.I om Φ h - c * G.M'.I om' Φ' h‖ * (qht h : ℝ) ^ N ≤ C := by sorry
