-- Prove2me | Theorems.hex_5a.hex_eb.Thm_PositivityTheory_ThKRed_HK_heckeL_ne_zero
-- name    : PositivityTheory.ThKRed.HK.heckeL_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:44:32.893955+00:00
-- url     : https://prove2.me/theorems/5aeb86c3-91b1-5842-942e-b158f3126d83
-- title:
--   HK: hecke L ne zero
-- statement:
--   The HK construction uses the hecke L ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeightConstants/Bridge.lean#L173-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeightConstants/Bridge.lean#L173-L219

import Mathlib
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_6b.hex_78.Def_Development_WeilBound_ThetaLifts_Reductions_WeightConstants_Bridge
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKRed PositivityTheory.ThKRed.HK
open NumberField IsDedekindDomain Complex Topology
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open Formalism.L2.Host (HChar atInf atFin unif unif_spec)
open GlobalTheory.CMVal (IsHeckeL IsCMType eulerFactor)
variable {E : Type} [Field E] [NumberField E]

theorem PositivityTheory.ThKRed.HK.heckeL_ne_zero [IsTotallyComplex E] {I : Type} [Fintype I] {φ : I → E →+* ℂ} (hφ : IsCMType φ)
    {χ : HChar E} {n : I → ℤ} (hu : χ.IsUnitary) (hn : χ.HasInf φ n) (h0 : ∃ i, n i ≠ 0) :
    ∃ L, IsHeckeL χ L ∧ ∀ z : ℤ, (∀ i, 0 < 2 * z + |n i|) → L z ≠ 0 := by sorry
