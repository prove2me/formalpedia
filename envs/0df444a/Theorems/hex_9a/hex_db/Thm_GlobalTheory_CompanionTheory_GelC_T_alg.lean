-- Prove2me | Theorems.hex_9a.hex_db.Thm_GlobalTheory_CompanionTheory_GelC_T_alg
-- name    : GlobalTheory.CompanionTheory.GelC.T_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:07:55.000131+00:00
-- url     : https://prove2.me/theorems/9adb2e7e-8ced-40f2-8a22-2f6e6826f309
-- title:
--   Gel C: T alg
-- statement:
--   The Gel C construction uses the T alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorsCommute.lean#L112-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorsCommute.lean#L112-L122

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_0d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelC
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.RCalc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem GlobalTheory.CompanionTheory.GelC.T_alg (p q u v t w : A) (ε ε' : ℂ) (h1 : p * u - u * p = t) (h2 : p * v - v * p = w)
    (h3 : q * u - u * q = w) (h4 : q * v - v * q = -t) :
    ((1 / 2 : ℂ) • (p + ε • q)) * ((1 / 2 : ℂ) • (u + ε' • v)) - ((1 / 2 : ℂ) • (u + ε' • v)) * ((1 / 2 : ℂ) • (p + ε • q)) =
      (1 / 4 : ℂ) • (t + (ε + ε') • w - (ε * ε') • t) := by sorry
