-- Prove2me | Theorems.hex_ac.hex_d2.Thm_GlobalTheory_ThKCentreSmall_exists_monic
-- name    : GlobalTheory.ThKCentreSmall.exists_monic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:19.186874+00:00
-- url     : https://prove2.me/theorems/acd26211-c095-5b83-83df-6f6dcfd64524
-- title:
--   Th KCentre Small: exists monic
-- statement:
--   The Th KCentre Small construction uses the exists monic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/IterateDopSum.lean#L283-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/IterateDopSum.lean#L283-L316

import Mathlib
import Definitions.hex_2b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZfinOfThetaSub
import Definitions.hex_a3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivativeStatement
import Definitions.hex_d1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealmapsIsomorphism
import Definitions.hex_e1.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaVanishing
import Definitions.hex_e1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataThetaLinearStatement
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumActionOfPairStatement
import Definitions.hex_21.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataCountableRankStatement
import Definitions.hex_37.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelSmooth
import Definitions.hex_71.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineCorrespondsToLineStatement
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataTensorDecompositionStatement
import Definitions.hex_23.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeLineW
import Definitions.hex_8b.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeLineV
import Definitions.hex_2f.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralKInvariantStatement
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToGAdInfPointsStatement
import Definitions.hex_60.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineToGAdDerivativeStatement
import Definitions.hex_50.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_IterateDopSum
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory.WeakHolFamily GlobalTheory.ThK.FiniteLevelDerivatives
noncomputable section
open GlobalTheory GlobalTheory.ThKCentreSmall
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ}

theorem GlobalTheory.ThKCentreSmall.exists_monic (hσ : ∀ x, σ (σ x) = x) {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W}
    {om' : Rep σ G.V' G.W} (hKP : KP) (hT : IsTriple B G X om om') {c : E} (hc : c ≠ 0) (hcσ : σ c = -c)
    (z : List (ℝ → GAd σ (c • G.W.J.map σ)) →₀ ℂ) (hz : IsCentral σ (c • G.W.J.map σ) z) :
    ∃ (N : ℕ) (b : Fin N → ℂ), ∀ Φ ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁,
      (dop z)^[N] (fun x => G.M'.I om' Φ ((toGAd hσ G.W.J hc).symm x)) =
        ∑ i : Fin N, b i • (dop z)^[i.val] (fun x => G.M'.I om' Φ ((toGAd hσ G.W.J hc).symm x)) := by sorry
