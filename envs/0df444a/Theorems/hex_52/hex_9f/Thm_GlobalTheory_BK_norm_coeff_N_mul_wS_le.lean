-- Prove2me | Theorems.hex_52.hex_9f.Thm_GlobalTheory_BK_norm_coeff_N_mul_wS_le
-- name    : GlobalTheory.BK.norm_coeff_N_mul_wS_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:05:35.759345+00:00
-- url     : https://prove2.me/theorems/529f5f76-9215-50cc-b2a1-83b30a2248a4
-- title:
--   BK: norm coeff N mul w S le
-- statement:
--   The BK construction uses the norm coeff N mul w S le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilRingModHighDegreeProperty.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilRingModHighDegreeProperty.lean#L26-L30

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_52.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreeProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K]

theorem GlobalTheory.BK.norm_coeff_N_mul_wS_le (e : ℕ) (f : K⟦X⟧) (n : ℕ) :
    ‖coeff n (N K f)‖ * wS K e n ≤ ‖coeff n f‖ * wS K e n := by sorry
