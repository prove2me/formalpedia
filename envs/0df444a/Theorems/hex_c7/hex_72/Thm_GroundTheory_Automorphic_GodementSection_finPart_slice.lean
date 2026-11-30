-- Prove2me | Theorems.hex_c7.hex_72.Thm_GroundTheory_Automorphic_GodementSection_finPart_slice
-- name    : GroundTheory.Automorphic.GodementSection.finPart_slice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:24:31.824428+00:00
-- url     : https://prove2.me/theorems/c7722a57-3ba4-5bdf-bc77-5982d50896cb
-- title:
--   Godement Section: fin Part slice
-- statement:
--   The Godement Section construction uses the fin Part slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L109-L114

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

theorem GroundTheory.Automorphic.GodementSection.finPart_slice (g : GL (Fin 2) 𝔸[K]) (t : 𝔸[K]) :
    finPart (![0, t] ᵥ* (g : Matrix (Fin 2) (Fin 2) 𝔸[K])) =
      ![0, t.2] ᵥ* ((AdelicGLn.prodEquiv K 2 g).2 :
        Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) := by sorry
