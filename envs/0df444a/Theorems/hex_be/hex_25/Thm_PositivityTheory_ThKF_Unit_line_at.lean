-- Prove2me | Theorems.hex_be.hex_25.Thm_PositivityTheory_ThKF_Unit_line_at
-- name    : PositivityTheory.ThKF.Unit.line_at
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:23:16.29727+00:00
-- url     : https://prove2.me/theorems/be25b5bc-41f6-5f3c-9d60-b19984d7fd67
-- title:
--   Unit: line at
-- statement:
--   The Unit construction uses the line at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/FockSecondActionMatrixUnitEq.lean#L110-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/FockSecondActionMatrixUnitEq.lean#L110-L124

import Definitions.hex_e2.hex_1d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsGreatestProperInvariantSubmoduleOfSide
import Definitions.hex_d8.hex_4c.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensMax
import Definitions.hex_9d.hex_73.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_UnitDef
import Definitions.hex_f7.hex_7a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCount
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_1c.hex_07.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLParity
import Definitions.hex_3c.hex_16.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_FockSecondActionMatrixUnitEq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.Unit
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.ThK PiTensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKF.Unit.line_at {m P Q R S r s : ℕ} {κ : Type} [Fintype κ] (hcm : IsCMExt F E σ) {τ : ∀ w : InfinitePlace F, EmbOver E w}
    {J : Matrix (Fin m) (Fin m) (AE F E)} {b : ℂ} {C : InfinitePlace F → Matrix (Fin m) (Ix r s) ℂ}
    (hC : ∀ w, IsFrame (b • J.map (piInf (τ w))) (C w)) {o : UG (cA σ) J →* Module.End ℂ ((κ → AF F) → ℂ)}
    {Φ : Tens F P Q R S →ₗ[ℂ] SInf F κ} {act : Mat r s →ₗ[ℂ] Module.End ℂ (Formalism.BasicNotions.TH.Pol P Q R S)} {c : InfinitePlace F → ℂ}
    (h : ActsBy τ C o Φ act c) (w : InfinitePlace F) {Z : Mat r s} (hZ : Z ∈ upq r s) :
    ∃ γ ∈ RLines σ J, ∀ T, ActsD (evI F) (fun t => o (γ (Multiplicative.ofAdd t))) (Φ T)
      (Φ (atL w (act Z) T + (c w * Z.trace) • T)) := by sorry
