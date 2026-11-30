-- Prove2me | Theorems.hex_d0.hex_53.Thm_GlobalTheory_T_partial_fraction_coefficient_signs
-- name    : GlobalTheory.T.partial_fraction_coefficient_signs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:43:10.692186+00:00
-- url     : https://prove2.me/theorems/d053758a-865b-4710-9b16-b14711d28f9e
-- title:
--   T: partial fraction coefficient signs
-- statement:
--   The T construction uses the partial fraction coefficient signs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFractionCoefficientSignsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFractionCoefficientSignsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a8.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionCoefficientSigns
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_65.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionCoefficientSignsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.partial_fraction_coefficient_signs : ∀ {m : ℕ} (d : Fin (m + 1) → ℝ) (d' : Fin m → ℝ), Function.Injective (Sum.elim d d') → (∀ i, 0 < (-1 : ℝ) ^ above d d' (d i) * pfD d d' i) ∧ ∀ j, 0 < (-1 : ℝ) ^ above d d' (d' j) * pfR d d' j := by sorry
