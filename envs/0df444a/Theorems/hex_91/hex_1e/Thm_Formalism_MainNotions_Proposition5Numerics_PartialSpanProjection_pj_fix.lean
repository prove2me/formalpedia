-- Prove2me | Theorems.hex_91.hex_1e.Thm_Formalism_MainNotions_Proposition5Numerics_PartialSpanProjection_pj_fix
-- name    : Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.pj_fix
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:08:40.23291+00:00
-- url     : https://prove2.me/theorems/911e4f2e-c711-54c6-b49a-53cbba9acedf
-- title:
--   Partial Span Projection: pj fix
-- statement:
--   The Partial Span Projection construction uses the pj fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ProjectionMemPartialSpan.lean#L142-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ProjectionMemPartialSpan.lean#L142-L152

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
variable {ι : Type} (π : σ → ι)

theorem Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.pj_fix (j : ι) (q : MvPolynomial σ O →ₗ[O] MvPolynomial σ O) (Xj : Submodule O (MvPolynomial σ O))
    (hX : ∀ x ∈ Xj, x ∈ supported O {v | π v = j}) (hq : ∀ x ∈ Xj, q x = x) {F : MvPolynomial σ O}
    (hF : F ∈ Submodule.span O {y | ∃ x ∈ Xj, ∃ M ∈ supported O {v | π v ≠ j}, y = x * M}) :
    pj π j q F = F := by sorry
