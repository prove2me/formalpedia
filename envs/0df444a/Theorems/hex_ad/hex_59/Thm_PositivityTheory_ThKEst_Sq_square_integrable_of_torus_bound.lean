-- Prove2me | Theorems.hex_ad.hex_59.Thm_PositivityTheory_ThKEst_Sq_square_integrable_of_torus_bound
-- name    : PositivityTheory.ThKEst.Sq.square_integrable_of_torus_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:50:10.694264+00:00
-- url     : https://prove2.me/theorems/ad5900d5-73e1-5338-ab3b-0a0d7e4c6e3f
-- title:
--   Sq: square integrable of torus bound
-- statement:
--   The Sq construction uses the square integrable of torus bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableOfLatticeTorus.lean#L69-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableOfLatticeTorus.lean#L69-L129

import Definitions.hex_8e.hex_dc.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableIntegralHolds
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_32.hex_7c.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableOfLatticeTorus
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.Sq
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}

theorem PositivityTheory.ThKEst.Sq.square_integrable_of_torus_bound (hG : GrpTop) (hTh : ThetaBasic) {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
    {r s r' s' : ℕ} (hP : IsPair B M χX χW om r s r' s') (hX : EpsHerm σ X.J) (hW : EpsHerm σ W.J) {fr : Frame σ X.J}
    {fr' : Frame σ W.J} (hI : SiegelInt fr) (hI' : SiegelInt fr') {U : (Fin fr.r → ℝ) → ℝ} {V : (Fin fr'.r → ℝ) → ℝ}
    (hUm : Measurable U) (hVm : Measurable V)
    (hU : ∫⁻ s in Cone fr.r, ENNReal.ofReal (Real.exp (U s)) *
      ENNReal.ofReal (Real.exp (-(Module.finrank ℚ E * rho2 n s))) < ⊤)
    (hV : ∫⁻ t in Cone fr'.r, ENNReal.ofReal (Real.exp (2 * V t)) *
      ENNReal.ofReal (Real.exp (-(Module.finrank ℚ E * rho2 d t))) < ⊤)
    {Φ : (Fin n × Fin d → AF F) → ℂ} (hΦ : Φ ∈ schA F (Fin n × Fin d)) (hb : TorBd om fr fr' (fun s t => U s + V t) Φ)
    (μ : Measure (UA σ W.J)) (𝓕 : Set (UA σ W.J)) (hμ : μ.IsHaarMeasure) (h𝓕 : IsFundamentalDomain (ratU σ W.J) 𝓕 μ) :
    IntegrableOn (fun h => ‖M.I om Φ h‖ ^ 2) 𝓕 μ := by sorry
