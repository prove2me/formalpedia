-- Prove2me | Theorems.hex_b6.hex_6f.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_dual_map_of_isom
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.dual_map_of_isom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:27:36.323309+00:00
-- url     : https://prove2.me/theorems/b66fd321-83d8-50b9-af66-f45c994d98b8
-- title:
--   Trace Integrality: dual map of isom
-- statement:
--   The Trace Integrality construction uses the dual map of isom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsFrame.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsFrame.lean#L22-L29

import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
import Definitions.hex_bb.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.dual_map_of_isom (S : HSpace E) {L L' : Submodule (𝓞 E) S.V} (γ : S.V ≃ₗ[E] S.V)
    (hγ : ∀ x y, S.hT (γ x) (γ y) = S.hT x y) (hL : ∀ x, x ∈ L ↔ γ x ∈ L') {x : S.V}
    (hx : x ∈ dualSub S L) : γ x ∈ dualSub S L' := by sorry
