-- Prove2me | Theorems.hex_71.hex_0f.Thm_GroundTheory_Automorphic_GodementSection_archSlice_apply
-- name    : GroundTheory.Automorphic.GodementSection.archSlice_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:28:14.623895+00:00
-- url     : https://prove2.me/theorems/710f3fdc-6072-5188-88fe-df2929924254
-- title:
--   Godement Section: arch Slice apply
-- statement:
--   The Godement Section construction uses the arch Slice apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L245-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L245-L249

import Mathlib
import Definitions.hex_10.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GodementSection
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.GodementSection.archSlice_apply (φ : 𝓢(Fin 2 → mixedSpace K, ℂ)) (g : GL (Fin 2) (InfiniteAdeleRing K))
    (a : InfiniteAdeleRing K) :
    archSlice φ g (homeomorphMixedSpace K a) =
      φ (infVec (![0, a] ᵥ* (g : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)))) := by sorry
