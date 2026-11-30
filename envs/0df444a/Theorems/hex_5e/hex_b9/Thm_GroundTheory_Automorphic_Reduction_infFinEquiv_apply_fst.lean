-- Prove2me | Theorems.hex_5e.hex_b9.Thm_GroundTheory_Automorphic_Reduction_infFinEquiv_apply_fst
-- name    : GroundTheory.Automorphic.Reduction.infFinEquiv_apply_fst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:18:16.541905+00:00
-- url     : https://prove2.me/theorems/5eb96c2e-91f3-4e1c-9bbc-8145f93f3cd7
-- title:
--   Reduction: inf Fin Equiv apply fst
-- statement:
--   The Reduction construction uses the inf Fin Equiv apply fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMeasure.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMeasure.lean#L87-L88

import Mathlib
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_f2.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasurable
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory TopologicalSpace
open scoped NumberField.AdeleRing RestrictedProduct ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.Reduction.infFinEquiv_apply_fst {n : ℕ} (g : AdelicGLn.AdelicGL K n) (w : InfinitePlace K) :
    (infFinEquiv g).1 w = infAt w g := by sorry
