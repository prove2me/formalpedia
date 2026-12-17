-- Prove2me | Theorems.hex_4a.hex_ba.Thm_UpperTheory_span_real_matrix_mulVec_infinitePlace_embedding_eq_top
-- name    : UpperTheory.span_real_matrix_mulVec_infinitePlace_embedding_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:29:29.811638+00:00
-- url     : https://prove2.me/theorems/4aba30c2-ec27-5844-b298-8847466e1674
-- title:
--   Upper Theory: span real matrix mul Vec infinite Place embedding eq top
-- statement:
--   The Upper Theory construction uses the span real matrix mul Vec infinite Place embedding eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/SpanRealMatrixMulVecInfinitePlaceEmbeddingEqTop.lean#L8-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/SpanRealMatrixMulVecInfinitePlaceEmbeddingEqTop.lean#L8-L28

import Definitions.hex_32.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LineBasis
import Definitions.hex_76.hex_f1.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_SpanRealMatrixMulVecInfinitePlaceEmbeddingEqTop
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo Polynomial
open scoped Matrix TensorProduct Classical
open UpperTheory.Gal.W2

theorem UpperTheory.span_real_matrix_mulVec_infinitePlace_embedding_eq_top :
    ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (n : ℕ), UpperTheory.Gal.W2.ArchSpan → ∀ S : InfinitePlace F → Matrix (Fin n) (Fin n) ℂ, (∀ v, (S v).det ≠ 0) → Submodule.span ℝ (Set.range fun (x : Fin n → F) (v : InfinitePlace F) => S v *ᵥ fun i => v.embedding (x i)) = ⊤ := by sorry
