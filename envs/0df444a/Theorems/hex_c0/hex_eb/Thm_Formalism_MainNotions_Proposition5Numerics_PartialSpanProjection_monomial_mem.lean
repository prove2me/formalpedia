-- Prove2me | Theorems.hex_c0.hex_eb.Thm_Formalism_MainNotions_Proposition5Numerics_PartialSpanProjection_monomial_mem
-- name    : Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.monomial_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T19:10:07.315601+00:00
-- url     : https://prove2.me/theorems/c0eb93c0-5805-5173-827f-bcc270fd4281
-- title:
--   Partial Span Projection: monomial mem
-- statement:
--   The Partial Span Projection construction uses the monomial mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ProjectionMemPartialSpan.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ProjectionMemPartialSpan.lean#L69-L76

import Definitions.hex_2b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDefs
import Definitions.hex_f9.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ProjectionMemPartialSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection
variable {O : Type} [CommRing O] {σ : Type}

theorem Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.monomial_mem {S : Set σ} {a : σ →₀ ℕ} (c : O) (ha : ∀ v ∈ a.support, v ∈ S) :
    monomial a c ∈ supported O S := by sorry
