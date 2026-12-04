-- Prove2me | Theorems.hex_6c.hex_00.Thm_PositivityTheory_Sph_avgQ_add
-- name    : PositivityTheory.Sph.avgQ_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:50:11.957989+00:00
-- url     : https://prove2.me/theorems/6c00c5af-ddbf-5a75-a50b-3bdb3ec48d00
-- title:
--   Sph: avg Q add
-- statement:
--   The Sph construction uses the avg Q add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunAvg.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunAvg.lean#L56-L60

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_e4.hex_b9.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunAvg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
variable {Γ : Type} [Group Γ]

theorem PositivityTheory.Sph.avgQ_add {H : Subgroup Γ} (h0 : H.index ≠ 0) (f g : Γ → ℂ) :
    avgQ H (fun x => f x + g x) = avgQ H f + avgQ H g := by sorry
