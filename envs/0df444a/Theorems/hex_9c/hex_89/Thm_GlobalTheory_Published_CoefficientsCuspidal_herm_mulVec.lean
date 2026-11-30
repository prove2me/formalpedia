-- Prove2me | Theorems.hex_9c.hex_89.Thm_GlobalTheory_Published_CoefficientsCuspidal_herm_mulVec
-- name    : GlobalTheory.Published.CoefficientsCuspidal.herm_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:56:44.202352+00:00
-- url     : https://prove2.me/theorems/9c89d81a-0f49-5754-8223-5e8c61b8429a
-- title:
--   Coefficients Cuspidal: herm mul Vec
-- statement:
--   The Coefficients Cuspidal construction uses the herm mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/DiscreteSeriesUnitary₂/DiscreteSeriesCoefficientsCuspidalIffOneSided.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/DiscreteSeriesUnitary₂/DiscreteSeriesCoefficientsCuspidalIffOneSided.lean#L28-L32

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_a7.hex_00.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesCoefficientsCuspidalIffOneSided_9f829265995ab5e0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.CoefficientsCuspidal
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.Published.CoefficientsCuspidal.herm_mulVec (g : UJ ε) (a b : Fin n → ℂ) :
    herm (Jm ε) (umat g *ᵥ a) (umat g *ᵥ b) = herm (Jm ε) a b := by sorry
