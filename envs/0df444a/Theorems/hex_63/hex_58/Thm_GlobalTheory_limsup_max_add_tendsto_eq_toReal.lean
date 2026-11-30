-- Prove2me | Theorems.hex_63.hex_58.Thm_GlobalTheory_limsup_max_add_tendsto_eq_toReal
-- name    : GlobalTheory.limsup_max_add_tendsto_eq_toReal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:33:32.11654+00:00
-- url     : https://prove2.me/theorems/63584fcb-a2f8-4897-8699-73e8de419921
-- title:
--   Global Theory: limsup max add tendsto eq to Real
-- statement:
--   The Global Theory construction uses the limsup max add tendsto eq to Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimsupMaxAddTendsto.lean#L12-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimsupMaxAddTendsto.lean#L12-L66

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_13.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimsupMaxAddTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory

theorem GlobalTheory.limsup_max_add_tendsto_eq_toReal (α : Type) (l : Filter α) [l.NeBot] (c f : α → ℝ)
    (c₀ κ M : ℝ) (hc : Filter.Tendsto c l (nhds c₀)) (hf : ∀ᶠ t in l, f t ≤ M) :
    Filter.limsup (fun t => max (c t + f t) (-κ)) l =
      (max ((c₀ : EReal) + Filter.limsup (fun t => (f t : EReal)) l) ((-κ : ℝ) : EReal)).toReal := by sorry
