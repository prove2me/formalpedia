-- Prove2me | Theorems.hex_99.hex_ec.Thm_PositivityTheory_ThKEst_Sq_torBd_sum
-- name    : PositivityTheory.ThKEst.Sq.torBd_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:49:43.850497+00:00
-- url     : https://prove2.me/theorems/99ecca4f-4b1d-5852-9aef-25a20feae590
-- title:
--   Sq: tor Bd sum
-- statement:
--   The Sq construction uses the tor Bd sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableOfLatticeTorus.lean#L26-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableOfLatticeTorus.lean#L26-L42

import Definitions.hex_8e.hex_dc.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableIntegralHolds
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_32.hex_7c.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableOfLatticeTorus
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

theorem PositivityTheory.ThKEst.Sq.torBd_sum {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}
    (hP : IsPair B M χX χW om r s r' s') {fr : Frame σ X.J} {fr' : Frame σ W.J}
    {e : (Fin fr.r → ℝ) → (Fin fr'.r → ℝ) → ℝ} {ι : Type} (T : Finset ι) (Φ : ι → (Fin n × Fin d → AF F) → ℂ)
    (hΦ : ∀ i, Φ i ∈ schA F (Fin n × Fin d)) (h : ∀ i, TorBd om fr fr' e (Φ i)) : TorBd om fr fr' e (∑ i ∈ T, Φ i) := by sorry
