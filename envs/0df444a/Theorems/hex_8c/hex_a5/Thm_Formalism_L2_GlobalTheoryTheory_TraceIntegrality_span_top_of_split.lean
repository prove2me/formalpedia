-- Prove2me | Theorems.hex_8c.hex_a5.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_span_top_of_split
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.span_top_of_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:38:42.136135+00:00
-- url     : https://prove2.me/theorems/8ca5e2cb-d4fb-58bb-83e5-fdf5e3d6e029
-- title:
--   Trace Integrality: span top of split
-- statement:
--   The Trace Integrality construction uses the span top of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieP.lean#L142-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieP.lean#L142-L192

import Definitions.hex_f5.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTie
import Definitions.hex_4c.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.span_top_of_split (S S' : HSpace E) (ι : S'.V →ₗ[E] S.V) (hι : HSpace.IsIsomEmb S' S ι) (z0 : S.V)
    (horth : ∀ x, S.hT (ι x) z0 = 0) (T : ℕ) (hT0 : T ≠ 0) (hz0 : S.hT z0 z0 = (T : E))
    (γ : S.V ≃ₗ[E] S.V) (L : Submodule (𝓞 E) S.V) (hspan : Submodule.span E (L : Set S.V) = ⊤)
    (L' : Submodule (𝓞 E) S'.V)
    (htil : Formalism.HermitianLatticesTheory.gmap γ L = L'.map (ι.restrictScalars (𝓞 E)) ⊔ Submodule.span (𝓞 E) {z0}) :
    Submodule.span E (L' : Set S'.V) = ⊤ := by sorry
