-- Prove2me | Theorems.hex_98.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_infPart_slice
-- name    : GroundTheory.Automorphic.GodementSection.infPart_slice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:29:27.314542+00:00
-- url     : https://prove2.me/theorems/987c02db-2951-5166-a194-492af0916ce0
-- title:
--   Godement Section: inf Part slice
-- statement:
--   The Godement Section construction uses the inf Part slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L101-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L101-L107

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

theorem GroundTheory.Automorphic.GodementSection.infPart_slice (g : GL (Fin 2) 𝔸[K]) (t : 𝔸[K]) :
    infPart (![0, t] ᵥ* (g : Matrix (Fin 2) (Fin 2) 𝔸[K])) =
      infVec (![0, t.1] ᵥ* ((AdelicGLn.prodEquiv K 2 g).1 :
        Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K))) := by sorry
