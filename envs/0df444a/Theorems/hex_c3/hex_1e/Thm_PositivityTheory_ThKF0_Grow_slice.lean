-- Prove2me | Theorems.hex_c3.hex_1e.Thm_PositivityTheory_ThKF0_Grow_slice
-- name    : PositivityTheory.ThKF0.Grow.slice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:14:03.625185+00:00
-- url     : https://prove2.me/theorems/c31ed30c-306b-589b-9656-4c62706f19e7
-- title:
--   Grow: slice
-- statement:
--   The Grow construction uses the slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowSob.lean#L31-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowSob.lean#L31-L118

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_cc.hex_b9.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSobA
import Definitions.hex_40.hex_85.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSobB
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_bc.hex_dc.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.ThKF0.Split
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKF0.Grow.slice {D : ℕ} (b : Module.Basis (Fin D) ℝ (V F κ)) : ∃ μ, IsHaar μ ∧ ∃ (C : ℝ≥0) (k : ℕ), ∀ m : ℕ, 1 ≤ m →
    ∀ G : (κ → AF F) → ℝ≥0∞, Continuous G → (∀ u : κ → AF F, (∀ i, IntF (u i)) → ∀ x, G (x + (m : AF F) • u) = G x) →
      ∀ x, ∫⁻ t : Fin D → ℝ, G (x + ∑ i, lineA (b i) (t i)) ≤ C * (m : ℝ≥0∞) ^ k * ∫⁻ y, G y ∂μ := by sorry
