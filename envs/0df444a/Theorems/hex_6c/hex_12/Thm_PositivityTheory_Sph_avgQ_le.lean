-- Prove2me | Theorems.hex_6c.hex_12.Thm_PositivityTheory_Sph_avgQ_le
-- name    : PositivityTheory.Sph.avgQ_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:50:24.573143+00:00
-- url     : https://prove2.me/theorems/6c122f31-72e7-5e97-81fb-084764825319
-- title:
--   Sph: avg Q le
-- statement:
--   The Sph construction uses the avg Q le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunAvg.lean#L18-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunAvg.lean#L18-L44

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_e4.hex_b9.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunAvg
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem PositivityTheory.Sph.avgQ_le {H H' : Subgroup Γ} (hle : H' ≤ H) (h0 : H'.index ≠ 0) {f : Γ → ℂ}
    (hf : ∀ x, ∀ h ∈ H, f (x * h) = f x) : avgQ H' f = avgQ H f := by sorry
