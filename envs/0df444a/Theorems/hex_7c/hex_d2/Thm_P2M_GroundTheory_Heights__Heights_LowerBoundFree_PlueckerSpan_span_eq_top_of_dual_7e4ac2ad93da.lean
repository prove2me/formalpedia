-- Prove2me | Theorems.hex_7c.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerSpan_span_eq_top_of_dual_7e4ac2ad93da
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerSpan_span_eq_top_of_dual_7e4ac2ad93da
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:22:35.098005+00:00
-- url     : https://prove2.me/theorems/7cd2ee29-14ba-4a51-b5ff-ccd5b2f82b75
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Span span eq top of dual 7e4ac2ad93da: P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Span span eq top of dual 7e4ac2ad93da
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Span span eq top of dual 7e4ac2ad93da construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Span span eq top of dual 7e4ac2ad93da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PPlueckerSpan.lean#L64-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PPlueckerSpan.lean#L64-L90

import Mathlib
import Definitions.hex_f7.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPlueckerSpan
import Definitions.hex_bf.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPlueckerSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.PlueckerSpan

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerSpan_span_eq_top_of_dual_7e4ac2ad93da {Ω E : Type} [Field Ω] [AddCommGroup E] [Module Ω E] {s N M : ℕ}
    (b : Module.Basis (Fin N) Ω E) (φ : Fin M → Module.Dual Ω (⋀[Ω]^s E))
    (h : ∀ A : Fin s → Fin N, StrictMono A → ∃ a : Fin M → Ω, ∀ A' : Fin s → Fin N, StrictMono A' →
      ∑ m, a m * φ m (exteriorPower.ιMulti Ω s (b ∘ A')) = if A' = A then 1 else 0) :
    Submodule.span Ω (Set.range φ) = ⊤ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«PlueckerSpan».«span_eq_top_of_dual» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerSpan_span_eq_top_of_dual_7e4ac2ad93da
