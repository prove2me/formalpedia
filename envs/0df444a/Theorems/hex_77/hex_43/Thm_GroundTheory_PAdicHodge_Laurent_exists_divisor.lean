-- Prove2me | Theorems.hex_77.hex_43.Thm_GroundTheory_PAdicHodge_Laurent_exists_divisor
-- name    : GroundTheory.PAdicHodge.Laurent.exists_divisor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:40:03.090976+00:00
-- url     : https://prove2.me/theorems/774379b6-6193-587a-a05f-492fbb7fd8af
-- title:
--   Laurent: exists divisor
-- statement:
--   The Laurent construction uses the exists divisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivisor.lean#L219-L492
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivisor.lean#L219-L492

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
import Definitions.hex_be.hex_44.Def_GroundTheory_PAdicHodge_RobbaDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {r s : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.exists_divisor [IsDiscreteValuationRing (normInteger K)] (hr : 0 < r) {t : ℕ → ℝ}
    (ht0 : t 0 = r) (hmono : Monotone t) (ht1 : ∀ k, t k < 1) (hlim : ∀ ρ < 1, ∃ k, ρ ≤ t k)
    {q' : ℝ} (hq' : 0 < q') (hbig : ∀ x : K, 1 < ‖x‖ → 1 ≤ q' * ‖x‖) {n₀ : ℕ → ℕ}
    (hn₀ : ∀ k, q' ≤ t (k + 1) ^ n₀ k) (hβ : ∀ k, (t k / t (k + 1)) ^ n₀ k ≤ (1 / 2) ^ (k + 1))
    {d : ℕ → ℤ → K} (hd : ∀ k ρ, 0 < ρ → ConvergesAt (d k) ρ) (hd0 : ∀ k, d k ≠ 0)
    (hv : ∀ k, ∃ v, IsUnitOn v r (t (k + 1)) ∧ Laurent.cmul (d k) v = d (k + 1)) :
    ∃ D : ℤ → K, (∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt D ρ) ∧
      ∀ m, ∃ u, IsUnitOn u r (t (m + 1)) ∧ D = Laurent.cmul (d m) u := by sorry
