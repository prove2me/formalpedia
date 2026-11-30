-- Prove2me | Theorems.hex_b6.hex_b3.Thm_PositivityTheory_RgDs_Hilb_hq_iso
-- name    : PositivityTheory.RgDs.Hilb.hq_iso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:44:59.882297+00:00
-- url     : https://prove2.me/theorems/b6b3860c-2b92-5b76-92b8-b320ada586dc
-- title:
--   Hilb: hq iso
-- statement:
--   The Hilb construction uses the hq iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/DiscreteSeries/DiscreteSeriesCovers/DiscreteSeriesHilbert/HilbertSquareIntegrableOfSignature.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/DiscreteSeries/DiscreteSeriesCovers/DiscreteSeriesHilbert/HilbertSquareIntegrableOfSignature.lean#L34-L36

import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_55.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamMemLpOfNe
import Definitions.hex_b1.hex_4c.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_HilbertSquareIntegrableOfSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgDs PositivityTheory.RgDs.Hilb
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}

theorem PositivityTheory.RgDs.Hilb.hq_iso (hrep : IsURepOn (UJset ε) (sigLam ε Ψ T.w)) (g : Formalism.REAL.UJ ε) (v : Hlam ε Ψ T.w) :
    ‖sigLam ε Ψ T.w (Formalism.MainNotions.S.umat g) v‖ = ‖v‖ := by sorry
