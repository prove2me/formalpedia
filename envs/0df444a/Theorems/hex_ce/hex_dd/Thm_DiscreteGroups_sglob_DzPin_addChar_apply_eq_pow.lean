-- Prove2me | Theorems.hex_ce.hex_dd.Thm_DiscreteGroups_sglob_DzPin_addChar_apply_eq_pow
-- name    : DiscreteGroups.sglob.DzPin.addChar_apply_eq_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:13:56.412572+00:00
-- url     : https://prove2.me/theorems/ceddabb9-ce0e-56a5-84ca-fb8943dd728c
-- title:
--   Dz Pin: add Char apply eq pow
-- statement:
--   The Dz Pin construction uses the add Char apply eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzPinA.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzPinA.lean#L68-L72

import Mathlib
import Definitions.hex_f9.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValMain
import Definitions.hex_2c.hex_ef.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzPin

theorem DiscreteGroups.sglob.DzPin.addChar_apply_eq_pow {g : ℕ} [Fact g.Prime] (ψ₀ : AddChar (ZMod g) Circle) (y : ZMod g) :
    ((ψ₀ y : Circle) : ℂ) = ((ψ₀ 1 : Circle) : ℂ) ^ y.val := by sorry
