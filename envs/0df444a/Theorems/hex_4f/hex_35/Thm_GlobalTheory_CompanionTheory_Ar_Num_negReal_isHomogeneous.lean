-- Prove2me | Theorems.hex_4f.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Num_negReal_isHomogeneous
-- name    : GlobalTheory.CompanionTheory.Ar.Num.negReal_isHomogeneous
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:49:20.435414+00:00
-- url     : https://prove2.me/theorems/4f35a391-d09e-4667-824c-bfcf1835b018
-- title:
--   Num: neg Real is Homogeneous
-- statement:
--   The Num construction uses the neg Real is Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/HasExpansionOfMemSpan.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/HasExpansionOfMemSpan.lean#L20-L24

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

theorem GlobalTheory.CompanionTheory.Ar.Num.negReal_isHomogeneous {N n : ℕ} {P : MvPolynomial (Fin N) ℤ} (hP : P.IsHomogeneous n) :
    (negReal N P).IsHomogeneous n := by sorry
