-- Prove2me | Theorems.hex_6c.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Num_cycNum_mul
-- name    : GlobalTheory.CompanionTheory.Ar.Num.cycNum_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:31:23.720232+00:00
-- url     : https://prove2.me/theorems/6ceea80d-c426-5390-81ce-f70259dd82ff
-- title:
--   Num: cyc Num mul
-- statement:
--   The Num construction uses the cyc Num mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/CycleNumberMulExpand.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/CycleNumberMulExpand.lean#L10-L11

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_7c.hex_21.Def_Development_WeilBound_CoreStatements_IdealCycleValues_CycNumMulExpansion
import Definitions.hex_a7.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleNumberMulExpand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num

theorem GlobalTheory.CompanionTheory.Ar.Num.cycNum_mul : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (σ : Type) (Z : Ideal (MRing ι O) → ℤ) (cls : σ → K → ℤ) (H G : MvPolynomial σ ℝ) (Q : List (K → ℤ)), cycNum Z cls (H * G) Q = ∑ μ ∈ G.support, G.coeff μ * cycNum Z cls H (classList cls μ ++ Q) := by sorry
