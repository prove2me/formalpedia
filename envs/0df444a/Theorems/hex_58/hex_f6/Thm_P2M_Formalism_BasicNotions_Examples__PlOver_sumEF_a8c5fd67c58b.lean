-- Prove2me | Theorems.hex_58.hex_f6.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_sumEF_a8c5fd67c58b
-- name    : P2M_Formalism_BasicNotions_Examples__PlOver_sumEF_a8c5fd67c58b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:35:49.607146+00:00
-- url     : https://prove2.me/theorems/58f63b40-449a-521b-bca8-263b5dce283a
-- title:
--   P2 M Formalism Basic Notions Examples  Pl Over sum EF a8c5fd67c58b: P2 M Formalism Basic Notions Examples  Pl Over sum EF a8c5fd67c58b
-- statement:
--   The P2 M Formalism Basic Notions Examples  Pl Over sum EF a8c5fd67c58b construction uses the P2 M Formalism Basic Notions Examples  Pl Over sum EF a8c5fd67c58b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlOver.lean#L102-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlOver.lean#L102-L120

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4b.hex_58.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.PlOver
open NumberField IsDedekindDomain
variable (D : D7)

theorem P2M_Formalism_BasicNotions_Examples__PlOver_sumEF_a8c5fd67c58b (p : ℕ) [hp : Fact p.Prime] :
    ∑ w : {w : D.what₂.places.Pl // D.what₂.places.resChar w = p},
      D.what₂.places.ramIdx w.1 * padicValNat p (Ideal.absNorm (D.plEq w.1).asIdeal) =
      Module.finrank ℚ D.what₂.LL := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«PlOver».«sumEF» := P2M_Formalism_BasicNotions_Examples__PlOver_sumEF_a8c5fd67c58b
