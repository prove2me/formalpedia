-- Prove2me | Theorems.hex_78.hex_d8.Thm_GlobalTheory_CompanionTheory_RgHe_hs_mul_le_mul
-- name    : GlobalTheory.CompanionTheory.RgHe.hs_mul_le_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:31:34.063581+00:00
-- url     : https://prove2.me/theorems/78d89835-1a47-5823-b430-d7266533203b
-- title:
--   Rg He: hs mul le mul
-- statement:
--   The Rg He construction uses the hs mul le mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HilbertSchmidtNormSubmultiplicative.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HilbertSchmidtNormSubmultiplicative.lean#L8-L23

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_6b.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HilbertSchmidtNormSubmultiplicative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHe

theorem GlobalTheory.CompanionTheory.RgHe.hs_mul_le_mul {m : ℕ} (P Q : Matrix (Fin m) (Fin m) ℂ) :
    Formalism.REAL.hs (P * Q) ≤ Formalism.REAL.hs P * Formalism.REAL.hs Q := by sorry
