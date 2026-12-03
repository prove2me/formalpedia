-- Prove2me | Theorems.hex_bb.hex_66.Thm_Formalism_L2_SG_LemmaN_orderOf_dvd_of_isProP
-- name    : Formalism.L2.SG.LemmaN.orderOf_dvd_of_isProP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:47:17.402148+00:00
-- url     : https://prove2.me/theorems/bb660cae-1f88-5692-ad49-3909c60f1964
-- title:
--   Lemma N: order Of dvd of is Pro P
-- statement:
--   The Lemma N construction uses the order Of dvd of is Pro P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/LemmaN.lean#L56-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/LemmaN.lean#L56-L80

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_e2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_LemmaN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LemmaN
open NumberField IsDedekindDomain Ideal

theorem Formalism.L2.SG.LemmaN.orderOf_dvd_of_isProP {p : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q]
    (hQ : IsProP p Q) {y : Q} (hy : IsOfFinOrder y) : ∃ k : ℕ, orderOf y ∣ p ^ k := by sorry
