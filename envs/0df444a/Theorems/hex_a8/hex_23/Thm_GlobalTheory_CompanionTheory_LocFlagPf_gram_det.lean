-- Prove2me | Theorems.hex_a8.hex_23.Thm_GlobalTheory_CompanionTheory_LocFlagPf_gram_det
-- name    : GlobalTheory.CompanionTheory.LocFlagPf.gram_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:03:01.397374+00:00
-- url     : https://prove2.me/theorems/a8231429-91c5-5934-8a37-6a96e2c6a97e
-- title:
--   Loc Flag Pf: gram det
-- statement:
--   The Loc Flag Pf construction uses the gram det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L172-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L172-L178

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocFlagPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n k : ℕ}

theorem GlobalTheory.CompanionTheory.LocFlagPf.gram_det (A : Matrix (Fin n) (Fin n) ℂ) (M : Matrix (Fin n) (Fin k) ℂ) (S : Matrix (Fin k) (Fin k) ℂ)
    (hS : S.det = 1) : ((A * (M * S))ᴴ * (A * (M * S))).det = ((A * M)ᴴ * (A * M)).det := by sorry
