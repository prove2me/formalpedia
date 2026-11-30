-- Prove2me | Theorems.hex_cf.hex_8b.Thm_GroundTheory_Automorphic_Reduction_coe_finset_prod_pos
-- name    : GroundTheory.Automorphic.Reduction.coe_finset_prod_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:13:26.038376+00:00
-- url     : https://prove2.me/theorems/cf8bfd60-e4dc-488c-ad9f-0874ead273e7
-- title:
--   Reduction: coe finset prod pos
-- statement:
--   The Reduction construction uses the coe finset prod pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L182-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L182-L187

import Mathlib
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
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
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.coe_finset_prod_pos {ι : Type*} (s : Finset ι) (f : ι → {r : ℝ // 0 < r}) :
    ((∏ i ∈ s, f i : {r : ℝ // 0 < r}) : ℝ) = ∏ i ∈ s, (f i : ℝ) := by sorry
