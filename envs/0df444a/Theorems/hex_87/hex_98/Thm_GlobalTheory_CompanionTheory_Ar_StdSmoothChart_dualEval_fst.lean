-- Prove2me | Theorems.hex_87.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_dualEval_fst
-- name    : GlobalTheory.CompanionTheory.Ar.StdSmoothChart.dualEval_fst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:16:07.161972+00:00
-- url     : https://prove2.me/theorems/8798161e-ef3b-476e-b41d-3628dae50c2e
-- title:
--   Std Smooth Chart: dual Eval fst
-- statement:
--   The Std Smooth Chart construction uses the dual Eval fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChart.lean#L65-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChart.lean#L65-L79

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_ac.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitFunctionHolomorphicStatement
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_fa.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open MvPolynomial
variable {R ι : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.Ar.StdSmoothChart.dualEval_fst [Fintype ι] (ψ : R →+* ℂ) (x v : ι → ℂ) (p : MvPolynomial ι R) :
    (dualEval ψ x v p).fst = eval₂ ψ x p ∧ (dualEval ψ x v p).snd = dirDeriv ψ x v p := by sorry
