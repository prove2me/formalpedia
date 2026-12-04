-- Prove2me | Theorems.hex_75.hex_ac.Thm_PositivityTheory_ThKEnd_Two_conj_unipU
-- name    : PositivityTheory.ThKEnd.Two.conj_unipU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:50:04.47114+00:00
-- url     : https://prove2.me/theorems/75ace021-7e1b-5ed3-b8e7-356540ac328b
-- title:
--   Two: conj unip U
-- statement:
--   The Two construction uses the conj unip U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/StabClosed.lean#L42-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/StabClosed.lean#L42-L65

import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Definitions.hex_e0.hex_de.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StageSub
import Definitions.hex_74.hex_ce.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StabClosed
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKG.Tow.Levi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁}

theorem PositivityTheory.ThKEnd.Two.conj_unipU {U : Submodule E (Fin d → E)} {γ m : UA σ W.J} (hγ : γ ∈ ratU σ W.J)
    (h1 : ∀ u ∈ U, ∃ u' ∈ U, mat γ *ᵥ incV F u = incV F u') (h2 : ∀ u ∈ U, ∃ u' ∈ U, mat γ⁻¹ *ᵥ incV F u = incV F u')
    (hm : m ∈ unipU σ W U) : γ⁻¹ * m * γ ∈ unipU σ W U := by sorry
