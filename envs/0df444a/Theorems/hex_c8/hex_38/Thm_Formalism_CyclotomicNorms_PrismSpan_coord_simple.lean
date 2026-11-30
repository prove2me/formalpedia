-- Prove2me | Theorems.hex_c8.hex_38.Thm_Formalism_CyclotomicNorms_PrismSpan_coord_simple
-- name    : Formalism.CyclotomicNorms.PrismSpan.coord_simple
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:55:29.492965+00:00
-- url     : https://prove2.me/theorems/c83889e1-2743-4952-bb52-d2b73819fefc
-- title:
--   Prism Span: coord simple
-- statement:
--   The Prism Span construction uses the coord simple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CyclotomicNorms/NonsquarefreeBounds/SpanQuadraticOfImage.lean#L80-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CyclotomicNorms/NonsquarefreeBounds/SpanQuadraticOfImage.lean#L80-L109

import Definitions.hex_92.hex_fa.Def_Formalism_CyclotomicNorms_StatementA
import Definitions.hex_fa.hex_da.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_SpanQuadraticOfImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module
open Formalism Formalism.CyclotomicNorms
open Formalism.CyclotomicNorms.PrismSpan
variable {k G : Type} [Field k] [Group G] {a : ℕ} {W : Fin a → Type}
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
variable (ρ : ∀ i, Representation k G (W i))
variable {ρ}

theorem Formalism.CyclotomicNorms.PrismSpan.coord_simple (hnt : ∀ i, Nontrivial (W i))
    (hspan : ∀ i, Submodule.span k (Set.range (ρ i)) = ⊤) (i : Fin a) :
    IsSimpleModule (alg ρ) (coordSub ρ i) := by sorry
