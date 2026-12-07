-- Prove2me | Theorems.hex_b5.hex_d4.Thm_PositivityTheory_ThKF0_chi_indep
-- name    : PositivityTheory.ThKF0.chi_indep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:41:35.978455+00:00
-- url     : https://prove2.me/theorems/b5d490a7-a505-55fe-82b9-f506c569c919
-- title:
--   Th KF0: chi indep
-- statement:
--   The Th KF0 construction uses the chi indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ChiIndep.lean#L18-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ChiIndep.lean#L18-L48

import Definitions.hex_7a.hex_2c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Vaceigen
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_ad.hex_5a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ChiIndep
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
open scoped TensorProduct NNReal Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LatVac
open PositivityTheory PositivityTheory.ThKF0
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
  {n d r s r' s' : ℕ} {X : Spc F E n} {W : Spc F E d}

theorem PositivityTheory.ThKF0.chi_indep (hB : B.IsGood σ) (hX : X.IsHerm σ B r s) (hW : W.IsSkew σ B r' s') {θ θ' : 𝓞 E} (h : (θ : E) + σ θ = 1)
    (h' : (θ' : E) + σ θ' = 1) {v : Pl F} {γ} (hγ : γ ∈ latAtV X W v) :
    B.ψ (⅟(2 : AF F) * symp (cA σ) (inclR (F := F) (AF F) (θ : E)) (incM F X.J) (incM F W.J) γ γ) =
      B.ψ (⅟(2 : AF F) * symp (cA σ) (inclR (F := F) (AF F) (θ' : E)) (incM F X.J) (incM F W.J) γ γ) := by sorry
