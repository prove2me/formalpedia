-- Prove2me | Theorems.hex_c6.hex_50.Thm_GroundTheory_PAdicHodge_TeichLift_exists_full_factor
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_full_factor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:35:13.135233+00:00
-- url     : https://prove2.me/theorems/c65015d5-45ad-5d76-b7ac-f18158d3c238
-- title:
--   Teich Lift: exists full factor
-- statement:
--   The Teich Lift construction uses the exists full factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BoundOfEventuallyAntitone.lean#L89-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BoundOfEventuallyAntitone.lean#L89-L132

import Mathlib
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_1a.hex_ee.Def_GroundTheory_PAdicHodge_BoundOfEventuallyAntitone
import Theorems.hex_d5.hex_40.Thm_GroundTheory_PAdicHodge_TeichLift_annHi_nonneg
import Theorems.hex_44.hex_a3.Thm_GroundTheory_PAdicHodge_TeichLift_tendsto_annHi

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
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
variable (hRE : T.RootExists)
include hRE

theorem GroundTheory.PAdicHodge.TeichLift.exists_full_factor {x : T.RobbaExt ρ0} (hx : x ≠ 0) :
    ∃ (ls : ℕ → List T.Pt) (hl : ∀ k, ∀ P ∈ ls k, T.ptRad P.1 ≤ annHi ρ0 k) (w : T.RobbaExt ρ0),
      x = (InfProd.ofLists T ρ0 ls (annHi ρ0) annHi_nonneg tendsto_annHi hl).prod * w ∧ w ≠ 0 ∧
      (∀ k, ∀ P ∈ ls k, ∀ hr : T.ptRad P.1 ≤ ρ0, T.ptEval P.2 hr x = 0) ∧
      ∀ Q : T.Pt, ∀ hQ : T.ptRad Q.1 ≤ (ρ0 : ℝ) / 2,
        T.ptEval Q.2 (hQ.trans (half_le_self ρ0.2.1.le)) w ≠ 0 := by sorry
