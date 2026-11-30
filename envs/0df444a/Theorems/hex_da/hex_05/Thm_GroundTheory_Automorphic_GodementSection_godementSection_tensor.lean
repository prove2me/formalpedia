-- Prove2me | Theorems.hex_da.hex_05.Thm_GroundTheory_Automorphic_GodementSection_godementSection_tensor
-- name    : GroundTheory.Automorphic.GodementSection.godementSection_tensor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:28:17.182218+00:00
-- url     : https://prove2.me/theorems/da05635e-f83b-5de1-b704-b0d0690d6921
-- title:
--   Godement Section: godement Section tensor
-- statement:
--   The Godement Section construction uses the godement Section tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L116-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L116-L140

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

theorem GroundTheory.Automorphic.GodementSection.godementSection_tensor (χ₁ χ₂ : HeckeCharacter K) (s : ℂ) (φ : 𝓢(Fin 2 → mixedSpace K, ℂ))
    (Φ : (Fin 2 → FiniteAdeleRing (𝓞 K) K) → ℂ) (g : GL (Fin 2) 𝔸[K]) :
    godementSection χ₁ χ₂ s (schwartzBruhatTensor2 φ Φ) g =
      archSection χ₁ χ₂ s φ (AdelicGLn.prodEquiv K 2 g).1 *
        finSection χ₁ χ₂ s Φ (AdelicGLn.prodEquiv K 2 g).2 := by sorry
