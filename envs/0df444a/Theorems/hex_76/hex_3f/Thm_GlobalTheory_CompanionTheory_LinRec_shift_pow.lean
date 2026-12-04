-- Prove2me | Theorems.hex_76.hex_3f.Thm_GlobalTheory_CompanionTheory_LinRec_shift_pow
-- name    : GlobalTheory.CompanionTheory.LinRec.shift_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:40:46.251719+00:00
-- url     : https://prove2.me/theorems/763f1852-806e-59bf-83cd-721d54720794
-- title:
--   Lin Rec: shift pow
-- statement:
--   The Lin Rec construction uses the shift pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundOfNatDegree.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundOfNatDegree.lean#L15-L20

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_f3.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundOfNatDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinRec

theorem GlobalTheory.CompanionTheory.LinRec.shift_pow (j : ℕ) (u : ℕ → ℂ) (i : ℕ) : (shift ^ j) u i = u (i + j) := by sorry
