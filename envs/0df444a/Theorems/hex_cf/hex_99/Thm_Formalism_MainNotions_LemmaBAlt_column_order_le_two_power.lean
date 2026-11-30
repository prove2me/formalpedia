-- Prove2me | Theorems.hex_cf.hex_99.Thm_Formalism_MainNotions_LemmaBAlt_column_order_le_two_power
-- name    : Formalism.MainNotions.LemmaBAlt.column_order_le_two_power
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:15:14.035627+00:00
-- url     : https://prove2.me/theorems/cf99c71a-b363-5913-87d4-702cc48760ca
-- title:
--   Lemma BAlt: column order le two power
-- statement:
--   The Lemma BAlt construction uses the column order le two power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L140-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L140-L169

import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.column_order_le_two_power [NeZero N] (p : ℕ) (hp : 2 ≤ p) (pos : Fin N → ℤ) (z : ℤ) (hmono : Monotone pos)
    (hz : ∀ i, pos i ≤ z) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ)
    (hpos : ∀ i j : Fin N, i < j → IsUsed mu c i → IsCostly mu c j → pos i < pos j) :
    oc (fun i => p ^ (z - pos i).toNat) mu c ≤ 2 * p ^ (z - pos 0).toNat := by sorry
