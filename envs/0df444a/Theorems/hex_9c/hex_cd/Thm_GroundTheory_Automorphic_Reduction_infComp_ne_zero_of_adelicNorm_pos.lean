-- Prove2me | Theorems.hex_9c.hex_cd.Thm_GroundTheory_Automorphic_Reduction_infComp_ne_zero_of_adelicNorm_pos
-- name    : GroundTheory.Automorphic.Reduction.infComp_ne_zero_of_adelicNorm_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:57:40.18134+00:00
-- url     : https://prove2.me/theorems/9ccdccdf-3aa8-4a55-80eb-bb529f728d6a
-- title:
--   Reduction: inf Comp ne zero of adelic Norm pos
-- statement:
--   The Reduction construction uses the inf Comp ne zero of adelic Norm pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionFinite.lean#L276-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionFinite.lean#L276-L282

import Mathlib
import Definitions.hex_81.hex_a8.Def_GroundTheory_AutomorphicForms_ReductionHeight
import Definitions.hex_9a.hex_84.Def_GroundTheory_AutomorphicForms_ReductionIdele
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_a0.hex_40.Def_GroundTheory_GlobalFields_IdeleGroups_Restricted
import Definitions.hex_5f.hex_29.Def_GroundTheory_GlobalFields_IdeleGroups_UnitBound
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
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
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.infComp_ne_zero_of_adelicNorm_pos {y : Fin n → 𝔸[K]} (h : 0 < adelicNorm y)
    (w : InfinitePlace K) : infComp w y ≠ 0 := by sorry
