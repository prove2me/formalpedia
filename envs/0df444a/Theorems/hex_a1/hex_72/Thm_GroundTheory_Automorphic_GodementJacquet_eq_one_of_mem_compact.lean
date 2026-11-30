-- Prove2me | Theorems.hex_a1.hex_72.Thm_GroundTheory_Automorphic_GodementJacquet_eq_one_of_mem_compact
-- name    : GroundTheory.Automorphic.GodementJacquet.eq_one_of_mem_compact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T07:59:44.047403+00:00
-- url     : https://prove2.me/theorems/a1722415-ec20-5cba-9ad4-b3919b5591e6
-- title:
--   Godement Jacquet: eq one of mem compact
-- statement:
--   The Godement Jacquet construction uses the eq one of mem compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJParabolicFubini.lean#L357-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJParabolicFubini.lean#L357-L377

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_92.hex_2e.Def_GroundTheory_AutomorphicForms_Measures
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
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
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Measure Topology Set
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α]

theorem GroundTheory.Automorphic.GodementJacquet.eq_one_of_mem_compact {G : Type*} [Group G] [TopologicalSpace G] (χ : G →* ℝ≥0)
    (hχ : Continuous χ) {K : Subgroup G} (hK : IsCompact (K : Set G)) {k : G} (hk : k ∈ K) :
    χ k = 1 := by sorry
