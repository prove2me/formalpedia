-- Prove2me | Theorems.hex_d0.hex_a1.Thm_GlobalTheory_ThK_SmoothDiff_isSmoothModerate_diff
-- name    : GlobalTheory.ThK.SmoothDiff.isSmoothModerate_diff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:52:47.863699+00:00
-- url     : https://prove2.me/theorems/d0a1e514-8a19-5765-90a5-a2102d727678
-- title:
--   Smooth Diff: is Smooth Moderate diff
-- statement:
--   The Smooth Diff construction uses the is Smooth Moderate diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicThetaLiftTwistIdentity.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicThetaLiftTwistIdentity.lean#L16-L27

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_eb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicThetaStatement
import Definitions.hex_f6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicThetaRealStatement
import Definitions.hex_2d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicThetaFiniteStatement
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicThetaGlobalStatement
import Definitions.hex_a4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicThetaUnfoldStatement
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftTwistIdentity
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SmoothDiff

theorem GlobalTheory.ThK.SmoothDiff.isSmoothModerate_diff : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf → G.q = 0 → 1 ≤ G.p →
    ∀ c : ℂ, ∀ Φ, ∀ Φ' ∈ G.M'.So B.ψ B.τ₁, PolMatch B G X R Rf Φ Φ' →
    ∀ c₀ : E, c₀ ≠ 0 → ∀ φ' : GAd σ (c₀ • G.W.J.map σ) → ℂ,
      (∀ (g : UA σ G.W.J) (g' : GAd σ (c₀ • G.W.J.map σ)), g.1 = g'.1 → φ' g' = G.M.I om Φ g - c * G.M'.I om' Φ' g) →
      GlobalTheory.SiegelSet.IsSmoothModerate σ (c₀ • G.W.J.map σ) φ' := by sorry
