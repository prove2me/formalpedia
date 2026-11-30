-- Prove2me | Theorems.hex_71.hex_7d.Thm_GlobalTheory_SpanMapTop_span_map_eq_top
-- name    : GlobalTheory.SpanMapTop.span_map_eq_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:04:19.640274+00:00
-- url     : https://prove2.me/theorems/717dec3d-3646-5477-98df-bb2ca7e4626e
-- title:
--   Span Map Top: span map eq top
-- statement:
--   The Span Map Top construction uses the span map eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanMapRepEqTop.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanMapRepEqTop.lean#L28-L42

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_72.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanMapRepEqTop
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SpanMapTop

theorem GlobalTheory.SpanMapTop.span_map_eq_top {Γ A B : Type} [CommRing A] [CommRing B] [Algebra A B] {r : ℕ}
    (f : Γ → Matrix (Fin r) (Fin r) A) (h : Submodule.span A (Set.range f) = ⊤) :
    Submodule.span B (Set.range fun g => (f g).map (algebraMap A B)) = ⊤ := by sorry
