-- Prove2me | Theorems.hex_74.hex_d9.Thm_GroundTheory_Automorphic_Reduction_continuous_posIdele_subtype
-- name    : GroundTheory.Automorphic.Reduction.continuous_posIdele_subtype
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:19:24.806579+00:00
-- url     : https://prove2.me/theorems/74d93086-6690-57f3-9bc6-15ba269026e3
-- title:
--   Reduction: continuous pos Idele subtype
-- statement:
--   The Reduction construction uses the continuous pos Idele subtype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L158-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L158-L162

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

theorem GroundTheory.Automorphic.Reduction.continuous_posIdele_subtype :
    Continuous fun r : {r : ℝ // 0 < r} => (posIdele (K := K) r.1 r.2 : IdeleGroup K) := by sorry
