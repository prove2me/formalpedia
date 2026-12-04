-- Prove2me | Theorems.hex_8d.hex_74.Thm_PositivityTheory_ThKF_PC_pol_le
-- name    : PositivityTheory.ThKF.PC.pol_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:13:28.053576+00:00
-- url     : https://prove2.me/theorems/8d741395-fe6c-5fd1-8f3e-1eb13fe16cec
-- title:
--   PC: pol le
-- statement:
--   The PC construction uses the pol le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/PolCount.lean#L19-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/PolCount.lean#L19-L56

import Definitions.hex_f2.hex_7d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCountDef
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Definitions.hex_f7.hex_7a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.PC
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKF.PC.pol_le (hV : VacLine) {n d P Q R S : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) {ψ : AddChar (AF F) ℂ}
    {τ : ∀ w : InfinitePlace F, EmbOver E w} {A : InfinitePlace F → Matrix (Fin n) (Ix P Q) ℂ}
    {C : InfinitePlace F → Matrix (Fin d) (Ix R S) ℂ} {Φ : Tens F P Q R S →ₗ[ℂ] SInf F (Fin n × Fin d)}
    (hcm : IsCMExt F E σ) (hψ : IsStd ψ) (hfr : Framed τ (incM F X.J) (incM F W.J) 1 Complex.I A C)
    (hθX : ∀ w, X.θ w * A w = A w * Jm P Q) (hθW : ∀ w, W.θ w * C w = C w * Jm R S) (hΦ : IsFockMap ψ τ M.co A C Φ) :
    M.Pol ψ τ ≤ LinearMap.range Φ := by sorry
