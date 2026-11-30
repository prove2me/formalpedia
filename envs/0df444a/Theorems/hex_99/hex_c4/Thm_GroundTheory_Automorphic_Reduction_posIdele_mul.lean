-- Prove2me | Theorems.hex_99.hex_c4.Thm_GroundTheory_Automorphic_Reduction_posIdele_mul
-- name    : GroundTheory.Automorphic.Reduction.posIdele_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:06:22.954304+00:00
-- url     : https://prove2.me/theorems/99c43a91-033b-57ce-ab52-333c6bae5582
-- title:
--   Reduction: pos Idele mul
-- statement:
--   The Reduction construction uses the pos Idele mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Reduction.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Reduction.lean#L101-L105

import Mathlib
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open MeasureTheory
open scoped Pointwise ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.posIdele_mul {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    posIdele (K := K) r hr * posIdele ρ hρ = posIdele (r * ρ) (mul_pos hr hρ) := by sorry
