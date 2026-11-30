-- Prove2me | Theorems.hex_cb.hex_ab.Thm_Formalism_CountingSumsFrames_harmonicFinrank_holds
-- name    : Formalism.CountingSumsFrames.harmonicFinrank_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T11:24:44.533964+00:00
-- url     : https://prove2.me/theorems/cbabe283-8281-46c3-8b51-fc039526aaa4
-- title:
--   Counting Sums Frames: harmonic Finrank holds
-- statement:
--   The Counting Sums Frames construction uses the harmonic Finrank holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PolynomialDimension/MultinomialDepth/HarmonicDecompositionHolds.lean#L678-L687
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PolynomialDimension/MultinomialDepth/HarmonicDecompositionHolds.lean#L678-L687

import Definitions.hex_41.hex_30.Def_Formalism_PolynomialDimension_StatementHar
import Definitions.hex_56.hex_78.Def_Formalism_PolynomialDimension_MultinomialDepth_HarmonicDecompositionHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.CountingSumsFrames
open Har2

theorem Formalism.CountingSumsFrames.harmonicFinrank_holds : HarDim := by sorry
