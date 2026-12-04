-- Prove2me | Theorems.hex_95.hex_86.Thm_PositivityTheory_Rg_Rs_diffstep_siegel_of_sr
-- name    : PositivityTheory.Rg.Rs.diffstep.siegel_of_sr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:40:19.833868+00:00
-- url     : https://prove2.me/theorems/9586b40f-e913-5059-bdd1-48cd37305cb5
-- title:
--   diffstep: siegel of sr
-- statement:
--   The diffstep construction uses the siegel of sr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConjugationDifferences/ExpDivExpEq.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConjugationDifferences/ExpDivExpEq.lean#L30-L39

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_b1.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConjugationDifferences_ExistsNatCastConjMem
import Definitions.hex_59.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConjugationDifferences_ExistsNormConjArchLe
import Definitions.hex_8c.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConjugationDifferences_ExpDivExpEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open scoped NumberField.AdeleRing Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
  GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.diffstep

theorem PositivityTheory.Rg.Rs.diffstep.siegel_of_sr {n : ℕ} {x : Fin n → ℝ} {t₀ : ℝ} (hx : ∀ r, -t₀ ≤ An.sr x r) :
    ∀ i j : Fin n, (j : ℕ) = i + 1 → Real.exp (-t₀) * Real.exp (x j) ≤ Real.exp (x i) := by sorry
