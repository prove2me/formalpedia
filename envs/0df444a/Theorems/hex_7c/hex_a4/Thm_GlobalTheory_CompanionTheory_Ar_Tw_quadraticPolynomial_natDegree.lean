-- Prove2me | Theorems.hex_7c.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Tw_quadraticPolynomial_natDegree
-- name    : GlobalTheory.CompanionTheory.Ar.Tw.quadraticPolynomial_natDegree
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:18:44.431107+00:00
-- url     : https://prove2.me/theorems/7ca435d6-90d0-40e5-8ef1-fc41bd3bd11a
-- title:
--   Tw: quadratic Polynomial nat Degree
-- statement:
--   The Tw construction uses the quadratic Polynomial nat Degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RingKrullDimTwistSucc.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RingKrullDimTwistSucc.lean#L27-L28

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_05.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RingKrullDimTwistSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Tw.quadraticPolynomial_natDegree (p : ℕ) (W : Ideal (MRing ι)) [Nontrivial (MRing ι ⧸ W)] : (quadP p W).natDegree = 2 := by sorry
