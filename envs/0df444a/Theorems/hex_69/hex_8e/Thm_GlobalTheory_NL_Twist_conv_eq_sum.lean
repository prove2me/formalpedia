-- Prove2me | Theorems.hex_69.hex_8e.Thm_GlobalTheory_NL_Twist_conv_eq_sum
-- name    : GlobalTheory.NL.Twist.conv_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:18:03.856801+00:00
-- url     : https://prove2.me/theorems/698e642d-4fab-4941-bb6f-b90b93bccce0
-- title:
--   Twist: conv eq sum
-- statement:
--   The Twist construction uses the conv eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowerSeriesTwistedScalingTriangularLaurent.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowerSeriesTwistedScalingTriangularLaurent.lean#L16-L27

import Mathlib
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_76.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesTwistedScalingTriangularLaurent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.Twist
variable {L M : Type} [Field L] [TopologicalSpace L] [AddCommGroup M] [Module L M]

theorem GlobalTheory.NL.Twist.conv_eq_sum (w : PowerSeries L) (g : ℤ → M) (m : ℤ) (hg : ∀ j < m, g j = 0) (k : ℤ) :
    conv w g k = ∑ i ∈ Finset.range ((k - m).toNat + 1), PowerSeries.coeff i w • g (k - i) := by sorry
