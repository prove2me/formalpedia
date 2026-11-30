-- Prove2me | Theorems.hex_90.hex_42.Thm_GlobalTheory_T_multAt_twist_quad_eq
-- name    : GlobalTheory.T.multAt_twist_quad_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:51:08.358236+00:00
-- url     : https://prove2.me/theorems/90428715-0196-4db3-bc00-e4afb1da4d98
-- title:
--   T: mult At twist quad eq
-- statement:
--   The T construction uses the mult At twist quad eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MultAtTwistQuadEqStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MultAtTwistQuadEqStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fc.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultAtTwistQuadEq
import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_22.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultAtTwistQuadEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory GlobalTheory.CompanionTheory.Ar.Tw
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.multAt_twist_quad_eq : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (p : ℕ) (J W : Ideal (MRing ι)), W ∈ J.minimalPrimes → (twist p W).IsPrime → multAt (J.map inc ⊔ Ideal.span {quad p}) (twist p W) = multAt J W := by sorry
