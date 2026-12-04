-- Prove2me | Theorems.hex_d7.hex_ad.Thm_PositivityTheory_Sph_out_mk_inv
-- name    : PositivityTheory.Sph.out_mk_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:49:07.267482+00:00
-- url     : https://prove2.me/theorems/d7adbb72-be38-5757-a835-330074461374
-- title:
--   Sph: out mk inv
-- statement:
--   The Sph construction uses the out mk inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunAvg.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunAvg.lean#L13-L16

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

theorem PositivityTheory.Sph.out_mk_inv {H : Subgroup Γ} {f : Γ → ℂ} (hf : ∀ x, ∀ h ∈ H, f (x * h) = f x) (g : Γ) :
    f (Quotient.out (g : Γ ⧸ H)) = f g := by sorry
