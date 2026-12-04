-- Prove2me | Theorems.hex_d4.hex_b0.Thm_PositivityTheory_ThKF0_Grow_Ht_exists_entries
-- name    : PositivityTheory.ThKF0.Grow.Ht.exists_entries
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:13:52.135483+00:00
-- url     : https://prove2.me/theorems/d4b0252d-7daf-5634-a6fb-9a5a6b9b07b3
-- title:
--   Ht: exists entries
-- statement:
--   The Ht construction uses the exists entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowHt.lean#L164-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowHt.lean#L164-L186

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Ht
open scoped Matrix NNReal ENNReal Classical TensorProduct
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F]
variable {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]
variable (F E)

theorem PositivityTheory.ThKF0.Grow.Ht.exists_entries : ∃ (ι : Type) (_ : Fintype ι) (β : Module.Basis ι (AF F) (AE F E)) (C : ℝ), 0 ≤ C ∧
    ∀ (n : ℕ) (g : GL (Fin n) (AE F E)), ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ heightGL F g ∧
      ∀ i j k, Sz m (C * heightGL F g) (β.repr (g.1 i j) k) := by sorry
