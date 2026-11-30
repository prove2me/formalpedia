-- Prove2me | Theorems.hex_b5.hex_8b.Thm_GlobalTheory_CompanionTheory_Casimir_Eu_Eu
-- name    : GlobalTheory.CompanionTheory.Casimir.Eu_Eu
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:05:37.997661+00:00
-- url     : https://prove2.me/theorems/b58beb69-e8c2-4b8d-baea-7dcaf8ac989c
-- title:
--   Casimir: Eu Eu
-- statement:
--   The Casimir construction uses the Eu Eu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasimirOperatorFormula.lean#L69-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasimirOperatorFormula.lean#L69-L86

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_7c.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirOperatorFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Casimir
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.Casimir.Eu_Eu {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) (s : Bool) (a c : Fin n) {g : Mat n}
    (hg : g ∈ GLs n) :
    Eu s a c (Eu s c a f) g =
      (1 / 2 : ℂ) • ((1 / 2 : ℂ) • (Rd (Matrix.single a c 1) (Rd (Matrix.single c a 1) f) g +
            (if s then -Complex.I else Complex.I) •
              Rd (Matrix.single a c 1) (Rd (Matrix.single c a Complex.I) f) g) +
        (if s then -Complex.I else Complex.I) •
          ((1 / 2 : ℂ) • (Rd (Matrix.single a c Complex.I) (Rd (Matrix.single c a 1) f) g +
            (if s then -Complex.I else Complex.I) •
              Rd (Matrix.single a c Complex.I) (Rd (Matrix.single c a Complex.I) f) g))) := by sorry
