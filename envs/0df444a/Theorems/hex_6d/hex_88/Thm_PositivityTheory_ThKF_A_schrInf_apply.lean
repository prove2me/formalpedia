-- Prove2me | Theorems.hex_6d.hex_88.Thm_PositivityTheory_ThKF_A_schrInf_apply
-- name    : PositivityTheory.ThKF.A.schrInf_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:35:43.022973+00:00
-- url     : https://prove2.me/theorems/6d88894e-0e28-583a-8bde-aaae36669469
-- title:
--   A: schr Inf apply
-- statement:
--   The A construction uses the schr Inf apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/NonemptyCoord.lean#L58-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/NonemptyCoord.lean#L58-L80

import Mathlib
import Definitions.hex_48.hex_c0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsCharNe
import Definitions.hex_7b.hex_85.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_NonemptyCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.A
open scoped TensorProduct NNReal ENNReal Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Real RealInnerProductSpace Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels PositivityTheory.ThKF.W GlobalTheory.HeisSchA GlobalTheory.RealWeil
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKF.A.schrInf_apply {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ)
    (v : (κ → mixedEmbedding.mixedSpace F) × (κ → mixedEmbedding.mixedSpace F))
    (f : (κ → mixedEmbedding.mixedSpace F) → ℂ) (z : κ → mixedEmbedding.mixedSpace F) :
    schrInf F ψ v f z = Complex.exp (((2 * π * tb z v.2 + π * tb v.1 v.2 : ℝ) : ℂ) * Complex.I) * f (z + v.1) := by sorry
