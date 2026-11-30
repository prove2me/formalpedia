-- Prove2me | Theorems.hex_a4.hex_70.Thm_Formalism_L2_FormalSeriesBounds_coeff_mvExp_partial
-- name    : Formalism.L2.FormalSeriesBounds.coeff_mvExp_partial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:01:22.076648+00:00
-- url     : https://prove2.me/theorems/a47088f8-496b-480b-9a2c-fd929958db6d
-- title:
--   Formal Series Bounds: coeff mv Exp partial
-- statement:
--   The Formal Series Bounds construction uses the coeff mv Exp partial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LemmaMJet.lean#L122-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LemmaMJet.lean#L122-L136

import Definitions.hex_ea.hex_fe.Def_Formalism_LocalToGlobal_CharacterGerms_LemmaMLin
import Definitions.hex_34.hex_b2.Def_Formalism_IncomingBounds_FlowDegreeBounds_ThmPJet
import Definitions.hex_b6.hex_eb.Def_Formalism_LocalToGlobal_CharacterGerms_LemmaMJet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open MvPowerSeries
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.BaseCaseIdentities (OrdGE)
variable {C : Type} [Field C] {σ τ : Type}

theorem Formalism.L2.FormalSeriesBounds.coeff_mvExp_partial {h : MvPowerSeries σ C} (hh : OrdGE 1 h) (N : ℕ) (m : σ →₀ ℕ)
    (hm : m.degree ≤ N) :
    coeff m (mvExp h) = coeff m (∑ k ∈ Finset.range (N + 1), ((k.factorial : C)⁻¹) • h ^ k) := by sorry
