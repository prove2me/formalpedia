-- Prove2me | Theorems.hex_9d.hex_80.Thm_PositivityTheory_ThKG_Tow_Pln_splitLat_le
-- name    : PositivityTheory.ThKG.Tow.Pln.splitLat_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:49:50.596471+00:00
-- url     : https://prove2.me/theorems/9d80053a-0a2c-59c0-afe0-2838e817f8c4
-- title:
--   Pln: split Lat le
-- statement:
--   The Pln construction uses the split Lat le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/PlaneBas.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/PlaneBas.lean#L20-L35

import Definitions.hex_b5.hex_05.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneForm
import Definitions.hex_cb.hex_8d.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneBas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.ThKG.Tow.Pln
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {v : Pl F} (τ : E →ₐ[F] Fv F v)

theorem PositivityTheory.ThKG.Tow.Pln.splitLat_le {n : ℕ} {L : Submodule (𝓞 E) (Fin n → E)}
    (N : Submodule (v.adicCompletionIntegers F) (Fin n → Fv F v)) (hN : ∀ z ∈ L, (fun i => τ (z i)) ∈ N) :
    splitLat τ L ≤ N := by sorry
