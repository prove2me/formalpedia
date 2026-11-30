-- Prove2me | Theorems.hex_59.hex_a7.Thm_GlobalTheory_T_periodic_metric_section_bound
-- name    : GlobalTheory.T.periodic_metric_section_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:47:22.262689+00:00
-- url     : https://prove2.me/theorems/59a71bef-e00f-4aa3-917c-5049b3ef7d66
-- title:
--   T: periodic metric section bound
-- statement:
--   The T construction uses the periodic metric section bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicMetricSectionBoundStatement.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicMetricSectionBoundStatement.lean#L8-L18

import Mathlib
import Definitions.hex_a6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicMetricSectionBound
import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_1d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicMetricSectionBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.periodic_metric_section_bound : ∀ {g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ) (hT : GlobalTheory.IsSiegel T)
    (M : Submodule ℤ (Fl g)) (hM : IsLat M) (H : (Fin g → ℂ) → ℝ) (hH : ContDiff ℝ ∞ H)
    (hHpos : ∀ z, 0 < H z) (u : (Fin g → ℂ) → ℂ) (hu : ContDiff ℝ ∞ u)
    (J : Fl g → (Fin g → ℂ) → ℂ) (hu_per : ∀ l ∈ M, ∀ z, u (z + per T l) = J l z * u z)
    (hdu_per : ∀ l ∈ M, ∀ z c, d01 u (z + per T l) (ev c) = J l z * d01 u z (ev c))
    (hH_per : ∀ l ∈ M, ∀ z, H (z + per T l) * ‖J l z‖ ^ 2 = H z) (k : ℝ) (hk : 0 < k)
    (heq : ∀ z, ∑ a, ∑ c, ((2 : ℂ) • T.map fun t => (t.im : ℂ)) a c *
      (d10 (fun z' => d01 u z' (ev c)) z (ev a) +
        d10 (fun z' => (Real.log (H z') : ℂ)) z (ev a) * d01 u z (ev c)) = k * u z),
    ∀ z, u z = 0 := by sorry
