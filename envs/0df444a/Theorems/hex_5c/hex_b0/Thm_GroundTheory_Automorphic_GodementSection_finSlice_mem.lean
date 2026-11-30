-- Prove2me | Theorems.hex_5c.hex_b0.Thm_GroundTheory_Automorphic_GodementSection_finSlice_mem
-- name    : GroundTheory.Automorphic.GodementSection.finSlice_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:24:25.524626+00:00
-- url     : https://prove2.me/theorems/5cb08777-b58c-5fee-98d2-13d8bfd7039d
-- title:
--   Godement Section: fin Slice mem
-- statement:
--   The Godement Section construction uses the fin Slice mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L142-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L142-L152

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

theorem GroundTheory.Automorphic.GodementSection.finSlice_mem {Φ : (Fin 2 → FiniteAdeleRing (𝓞 K) K) → ℂ}
    (hΦ : Φ ∈ finiteSchwartzBruhat2 K) (g : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)) :
    (fun b : FiniteAdeleRing (𝓞 K) K ↦
      Φ (![0, b] ᵥ* (g : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)))) ∈
        finiteSchwartzBruhat K := by sorry
