-- Prove2me | Theorems.hex_7d.hex_ad.Thm_GroundTheory_Automorphic_GJGlobal_norm_apply_le_norm_homeomorphMixedSpace
-- name    : GroundTheory.Automorphic.GJGlobal.norm_apply_le_norm_homeomorphMixedSpace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:15:07.08848+00:00
-- url     : https://prove2.me/theorems/7dadddfc-1742-5afb-8ea4-20413a4077af
-- title:
--   GJGlobal: norm apply le norm homeomorph Mixed Space
-- statement:
--   The GJGlobal construction uses the norm apply le norm homeomorph Mixed Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L19-L28

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Theorems.hex_5f.hex_ef.Thm_GroundTheory_Automorphic_Reduction_norm_apply_le_norm_homeomorphMixedSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.GJGlobal.norm_apply_le_norm_homeomorphMixedSpace (x : InfiniteAdeleRing K) (w : InfinitePlace K) :
    ‖x w‖ ≤ ‖homeomorphMixedSpace K x‖ := by sorry
