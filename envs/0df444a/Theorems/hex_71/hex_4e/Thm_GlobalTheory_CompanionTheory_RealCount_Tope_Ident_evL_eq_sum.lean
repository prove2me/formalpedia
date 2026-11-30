-- Prove2me | Theorems.hex_71.hex_4e.Thm_GlobalTheory_CompanionTheory_RealCount_Tope_Ident_evL_eq_sum
-- name    : GlobalTheory.CompanionTheory.RealCount.Tope.Ident.evL_eq_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:32:39.956522+00:00
-- url     : https://prove2.me/theorems/714ed0bf-23dc-42ad-b9eb-6876885b8423
-- title:
--   Ident: ev L eq sum
-- statement:
--   The Ident construction uses the ev L eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightPolynomialTraceIdentity.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightPolynomialTraceIdentity.lean#L30-L35

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_35.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialCoefficientComparison
import Definitions.hex_88.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightPolynomialTraceIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope GlobalTheory.CompanionTheory.RealCount.Tope.Ident
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCount.Tope.Ident.evL_eq_sum (z : Fin n → ℂˣ) (f : LP n) :
    evL z f = ∑ m ∈ f.coeff.support, f.coeff m * GlobalTheory.CompanionTheory.CoefId.mon m (fun a => (z a : ℂ)) := by sorry
