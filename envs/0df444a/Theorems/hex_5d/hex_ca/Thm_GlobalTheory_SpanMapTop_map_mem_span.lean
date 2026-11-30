-- Prove2me | Theorems.hex_5d.hex_ca.Thm_GlobalTheory_SpanMapTop_map_mem_span
-- name    : GlobalTheory.SpanMapTop.map_mem_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:04:19.075233+00:00
-- url     : https://prove2.me/theorems/5dca52a4-5589-5f65-b0fa-d2825252cbda
-- title:
--   Span Map Top: map mem span
-- statement:
--   The Span Map Top construction uses the map mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanMapRepEqTop.lean#L6-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanMapRepEqTop.lean#L6-L26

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

theorem GlobalTheory.SpanMapTop.map_mem_span {Γ A B : Type} [CommRing A] [CommRing B] [Algebra A B] {r : ℕ}
    (f : Γ → Matrix (Fin r) (Fin r) A) (M : Matrix (Fin r) (Fin r) A)
    (hM : M ∈ Submodule.span A (Set.range f)) :
    M.map (algebraMap A B) ∈
      Submodule.span B (Set.range fun g => (f g).map (algebraMap A B)) := by sorry
