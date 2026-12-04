-- Prove2me | Theorems.hex_cf.hex_e9.Thm_PositivityTheory_ThKF0_Grow_Ht_exists_sz
-- name    : PositivityTheory.ThKF0.Grow.Ht.exists_sz
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:13:52.778223+00:00
-- url     : https://prove2.me/theorems/cfe90168-1cf6-5be8-85d2-d2deba1511e2
-- title:
--   Ht: exists sz
-- statement:
--   The Ht construction uses the exists sz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowHt.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowHt.lean#L51-L55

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

theorem PositivityTheory.ThKF0.Grow.Ht.exists_sz {ι : Type} [Fintype ι] (a : ι → AF F) : ∃ (m : ℕ) (c : ℝ), 1 ≤ m ∧ 0 ≤ c ∧ ∀ i, Sz m c (a i) := by sorry
