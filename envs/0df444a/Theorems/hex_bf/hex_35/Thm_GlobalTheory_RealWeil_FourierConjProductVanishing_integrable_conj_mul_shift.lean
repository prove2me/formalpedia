-- Prove2me | Theorems.hex_bf.hex_35.Thm_GlobalTheory_RealWeil_FourierConjProductVanishing_integrable_conj_mul_shift
-- name    : GlobalTheory.RealWeil.FourierConjProductVanishing.integrable_conj_mul_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:32:34.712967+00:00
-- url     : https://prove2.me/theorems/bf3514cb-9e7c-55f2-a739-c4c2d288b82f
-- title:
--   Fourier Conj Product Vanishing: integrable conj mul shift
-- statement:
--   The Fourier Conj Product Vanishing construction uses the integrable conj mul shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchurEquivariantIsometryScalar.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchurEquivariantIsometryScalar.lean#L71-L76

import Mathlib
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_56.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurEquivariantIsometryScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open MeasureTheory GlobalTheory.RealWeil
noncomputable section
open Complex
open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace Real FourierTransform ContDiff SchwartzMap
open GlobalTheory GlobalTheory.RealWeil GlobalTheory.RealWeil.FourierConjProductVanishing
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {l : Type} [Fintype l]

theorem GlobalTheory.RealWeil.FourierConjProductVanishing.integrable_conj_mul_shift (f g : L2 l) (p : EuclideanSpace ℝ l) :
    Integrable (fun x => conj (f x) * g (x + p)) := by sorry
