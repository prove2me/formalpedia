-- Prove2me | Theorems.hex_ae.hex_ed.Thm_UpperTheory_diagonal_mul_archimedeanCurve_eq_unipotent_mul
-- name    : UpperTheory.diagonal_mul_archimedeanCurve_eq_unipotent_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T01:06:38.275189+00:00
-- url     : https://prove2.me/theorems/aeed0a45-a629-52c5-96b3-e0394c7aa207
-- title:
--   Upper Theory: diagonal mul archimedean Curve eq unipotent mul
-- statement:
--   The Upper Theory construction uses the diagonal mul archimedean Curve eq unipotent mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/DiagonalMulArchimedeanCurveEqUnipotentMul.lean#L96-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/DiagonalMulArchimedeanCurveEqUnipotentMul.lean#L96-L106

import Definitions.hex_fd.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_ThInf
import Definitions.hex_13.hex_3a.Def_Development_AutomorphicArithmetic_WhittakerHecke_DiagonalMulArchimedeanCurveEqUnipotentMul
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.TA
open UpperTheory.ConvolutionTheory.R2.G (FS2 nE)
open scoped Classical

theorem UpperTheory.diagonal_mul_archimedeanCurve_eq_unipotent_mul :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (D : Dat ℚ E) (y : (A ℚ)ˣ) (k : GL (Fin 2) (A E)) (t : ℝ),
        em E (aE y) * k * infGL E 2 (cv D k t) = nE D ![0, TR.sInf ℚ fun _ => t * re (y : A ℚ)] * (em E (aE y) * k) := by sorry
