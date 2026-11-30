-- Prove2me | Theorems.hex_c8.hex_73.Thm_GlobalTheory_CompanionTheory_TopClass_cjHom_apply
-- name    : GlobalTheory.CompanionTheory.TopClass.cjHom_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:34:37.949789+00:00
-- url     : https://prove2.me/theorems/c87349f5-e310-5ddf-b6a5-8755cbe8b43e
-- title:
--   Top Class: cj Hom apply
-- statement:
--   The Top Class construction uses the cj Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceSingleMulSingle.lean#L77-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceSingleMulSingle.lean#L77-L77

import Mathlib
import Definitions.hex_96.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_DiscreteSeriesTopClasses_StTopClass
import Definitions.hex_b6.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceSingleMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TopClass
open PositivityTheory.RgTw
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.TopClass.cjHom_apply (U : Mat n) (hU : IsUnit U.det) (X : Mat n) : cjHom U hU X = U⁻¹ * X * U := by sorry
