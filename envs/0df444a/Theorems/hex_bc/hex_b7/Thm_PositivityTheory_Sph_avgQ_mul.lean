-- Prove2me | Theorems.hex_bc.hex_b7.Thm_PositivityTheory_Sph_avgQ_mul
-- name    : PositivityTheory.Sph.avgQ_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:49:01.990632+00:00
-- url     : https://prove2.me/theorems/bcb7a42c-77f3-53c8-bf76-ca05f186a38f
-- title:
--   Sph: avg Q mul
-- statement:
--   The Sph construction uses the avg Q mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunAvg.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunAvg.lean#L46-L54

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

theorem PositivityTheory.Sph.avgQ_mul {N : Subgroup Γ} [N.Normal] {f : Γ → ℂ} (hf : ∀ x, ∀ h ∈ N, f (x * h) = f x) (k : Γ) :
    avgQ N (fun x => f (x * k)) = avgQ N f := by sorry
