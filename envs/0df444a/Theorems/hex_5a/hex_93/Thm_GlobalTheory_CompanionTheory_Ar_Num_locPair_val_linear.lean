-- Prove2me | Theorems.hex_5a.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Num_locPair_val_linear
-- name    : GlobalTheory.CompanionTheory.Ar.Num.locPair_val_linear
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:24.351813+00:00
-- url     : https://prove2.me/theorems/5a939206-9393-5326-87ed-e7c3692889bb
-- title:
--   Num: loc Pair val linear
-- statement:
--   The Num construction uses the loc Pair val linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/LocalPairValueLinear.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/LocalPairValueLinear.lean#L17-L18

import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_6c.hex_d5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SumSupportEq
import Definitions.hex_ce.hex_4c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EventualValue
import Definitions.hex_ff.hex_bd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocPairValLinear
import Definitions.hex_dd.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalPairValueLinear
import Theorems.hex_9e.hex_b1.Thm_UpperTheory_Reformulated_B_Qp9_locPair_val_linear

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

theorem GlobalTheory.CompanionTheory.Ar.Num.locPair_val_linear : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (σ : Type) [Fintype σ] (T : LocPair ι O σ) (P : Ideal (MRing ι O)), (∀ Gs Hs, T.val P (Gs + Hs) = T.val P Gs + T.val P Hs) ∧ (∀ (c : ℝ) Gs, T.val P (fun i => C c * Gs i) = c * T.val P Gs) ∧ ∀ (α : Type) (s : Finset α) (Gs : α → σ → MvPolynomial (σ ⊕ σ) ℝ), T.val P (fun i => ∑ a ∈ s, Gs a i) = ∑ a ∈ s, T.val P (Gs a) := by sorry
