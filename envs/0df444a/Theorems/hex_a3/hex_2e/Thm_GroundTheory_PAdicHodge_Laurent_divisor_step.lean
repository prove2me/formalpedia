-- Prove2me | Theorems.hex_a3.hex_2e.Thm_GroundTheory_PAdicHodge_Laurent_divisor_step
-- name    : GroundTheory.PAdicHodge.Laurent.divisor_step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:40:15.006157+00:00
-- url     : https://prove2.me/theorems/a32e10ee-48cd-5135-b9f6-35ec6ba62c6d
-- title:
--   Laurent: divisor step
-- statement:
--   The Laurent construction uses the divisor step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivisor.lean#L130-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivisor.lean#L130-L208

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

theorem GroundTheory.PAdicHodge.Laurent.divisor_step {t₀ t₁ q' δ : ℝ} {n₀ : ℕ} (hr : 0 < r) (h0 : r ≤ t₀) (h01 : t₀ ≤ t₁)
    (h1 : t₁ < 1) (hq' : 0 < q') (hbig : ∀ x : K, 1 < ‖x‖ → 1 ≤ q' * ‖x‖)
    (hn₀ : q' ≤ t₁ ^ n₀) (hδ : 0 < δ) (hB : max ((t₀ / t₁) ^ n₀) δ < 1)
    {d d' v D w : ℤ → K} (hd : ∀ ρ, 0 < ρ → ConvergesAt d ρ)
    (hd' : ∀ ρ, 0 < ρ → ConvergesAt d' ρ) (hv : IsUnitOn v r t₁) (hvd : Laurent.cmul d v = d')
    (hD : ∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt D ρ) (hw : IsUnitOn w r t₁)
    (hDw : D = Laurent.cmul d w) :
    ∃ D' w' z : ℤ → K, (∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt D' ρ) ∧
      (∀ s, r ≤ s → s < 1 → IsUnitOn w' r s) ∧ D' = Laurent.cmul d' w' ∧
      IsUnitOn z r t₁ ∧ D' = Laurent.cmul D z ∧
      ∀ ρ ∈ Set.Icc r t₀, gaussNorm (z - Pi.single 0 1) ρ ≤ max ((t₀ / t₁) ^ n₀) δ := by sorry
