-- Prove2me | Theorems.hex_5f.hex_27.Thm_GroundTheory_PAdicHodge_TeichLift_exists_factor_annulus
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_factor_annulus
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:33:38.93665+00:00
-- url     : https://prove2.me/theorems/5f27979b-6e0d-5382-8a2d-b67c438ac449
-- title:
--   Teich Lift: exists factor annulus
-- statement:
--   The Teich Lift construction uses the exists factor annulus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/CauchySeqOfIncrements.lean#L43-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/CauchySeqOfIncrements.lean#L43-L91

import Mathlib
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.TeichLift.exists_factor_annulus (hRE : T.RootExists) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < ρ0) :
    ∀ {x : T.RobbaExt ρ0}, x ≠ 0 → ∃ (l : List T.Pt) (y : T.RobbaExt ρ0),
      (∀ P ∈ l, a ≤ T.ptRad P.1 ∧ T.ptRad P.1 ≤ b) ∧ x = T.ptProd ρ0 l * y ∧ y ≠ 0 ∧
        ∀ σ, a ≤ σ → σ ≤ b → T.mult y σ = 0 := by sorry
