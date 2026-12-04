-- Prove2me | Theorems.hex_d1.hex_34.Thm_PositivityTheory_Sph_avgQ_smul
-- name    : PositivityTheory.Sph.avgQ_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:49:21.493595+00:00
-- url     : https://prove2.me/theorems/d1348d0c-57c1-5791-a2e3-7299977fd1ef
-- title:
--   Sph: avg Q smul
-- statement:
--   The Sph construction uses the avg Q smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunAvg.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunAvg.lean#L62-L64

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

theorem PositivityTheory.Sph.avgQ_smul (H : Subgroup Γ) (c : ℂ) (f : Γ → ℂ) : avgQ H (fun x => c * f x) = c * avgQ H f := by sorry
