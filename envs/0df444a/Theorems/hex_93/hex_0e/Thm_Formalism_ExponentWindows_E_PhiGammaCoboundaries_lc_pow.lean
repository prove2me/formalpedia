-- Prove2me | Theorems.hex_93.hex_0e.Thm_Formalism_ExponentWindows_E_PhiGammaCoboundaries_lc_pow
-- name    : Formalism.ExponentWindows.E.PhiGammaCoboundaries.lc_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:19:45.039005+00:00
-- url     : https://prove2.me/theorems/930e9d85-e6af-40ce-a98f-6a1134efca17
-- title:
--   Phi Gamma Coboundaries: lc pow
-- statement:
--   The Phi Gamma Coboundaries construction uses the lc pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/BaseGamC.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/BaseGamC.lean#L59-L61

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_01.hex_a8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_BaseGamC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.PhiGammaCoboundaries
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]

theorem Formalism.ExponentWindows.E.PhiGammaCoboundaries.lc_pow (B : Base O) (k : ℕ) : B.lc ^ k = C ((B.ℓ : O) ^ k) := by sorry
