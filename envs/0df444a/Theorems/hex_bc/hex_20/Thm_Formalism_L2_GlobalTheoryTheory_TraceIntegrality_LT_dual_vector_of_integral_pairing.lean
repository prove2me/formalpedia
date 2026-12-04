-- Prove2me | Theorems.hex_bc.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_dual_vector_of_integral_pairing
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.dual_vector_of_integral_pairing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:26:23.285455+00:00
-- url     : https://prove2.me/theorems/bc20101b-6af8-5af1-86ca-af0deba3fc89
-- title:
--   LT: dual vector of integral pairing
-- statement:
--   The LT construction uses the dual vector of integral pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTSpan.lean#L60-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTSpan.lean#L60-L108

import Definitions.hex_c5.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTLat
import Definitions.hex_0e.hex_42.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Module
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable (S : HSpace E) (hσ : ∀ (φ : E →+* ℂ) a, φ (star a) = star (φ a)) (hsig : S.SigOK)
    (hpos : S.IsPosDef) (M : Model S) (L : Submodule (𝓞 E) S.V) {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.dual_vector_of_integral_pairing (y : UU M L e) (hy0 : y ≠ 0)
    (hy : ∀ x ∈ abelian₂ S hσ hsig hpos M L e, ∃ n : ℤ, ⟪x, y⟫_ℝ = (n : ℝ)) :
    ∃ z : S.V, TrDual S L z ∧ z ≠ 0 ∧ (y : EuclideanSpace ℝ (Idx S)) = psi M z := by sorry
