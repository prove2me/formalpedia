-- Prove2me | Theorems.hex_a7.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_Num_hasExpansion_hsymmPart
-- name    : GlobalTheory.CompanionTheory.Ar.Num.hasExpansion_hsymmPart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:48:44.638445+00:00
-- url     : https://prove2.me/theorems/a7de13f9-da4f-4060-8609-6f8bea07304d
-- title:
--   Num: has Expansion hsymm Part
-- statement:
--   The Num construction uses the has Expansion hsymm Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/HasExpansionOfMemSpan.lean#L37-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/HasExpansionOfMemSpan.lean#L37-L64

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_55.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBundles
import Definitions.hex_46.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HasExpansionOfMemSpan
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
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Num.hasExpansion_hsymmPart {N k : ℕ} (hk : 1 ≤ k) (μ : k.Partition) :
    HasExpansion N k (hsymmPart (Fin N) ℤ μ) := by sorry
