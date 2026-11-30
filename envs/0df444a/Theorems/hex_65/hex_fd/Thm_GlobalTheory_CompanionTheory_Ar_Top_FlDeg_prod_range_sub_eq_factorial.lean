-- Prove2me | Theorems.hex_65.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_prod_range_sub_eq_factorial
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.prod_range_sub_eq_factorial
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:09:05.858827+00:00
-- url     : https://prove2.me/theorems/65fd61d1-c4a1-52b5-b863-5a3b3d08672f
-- title:
--   Fl Deg: prod range sub eq factorial
-- statement:
--   The Fl Deg construction uses the prod range sub eq factorial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RhoFactorialProductEq.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RhoFactorialProductEq.lean#L9-L25

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_fa.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RhoFactorialProductEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.prod_range_sub_eq_factorial (i n : ℕ) :
    ∏ k ∈ Finset.range n, (if i < k then ((k : ℝ) - (i : ℝ)) else 1) = (((n - 1 - i).factorial : ℕ) : ℝ) := by sorry
