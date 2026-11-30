-- Prove2me | Theorems.hex_d7.hex_2b.Thm_PositivityTheory_HtPt_Pflag_map_idxList
-- name    : PositivityTheory.HtPt.Pflag.map_idxList
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:48:48.555342+00:00
-- url     : https://prove2.me/theorems/d72bb8a1-433c-578b-808a-3705c3b4fd8e
-- title:
--   Pflag: map idx List
-- statement:
--   The Pflag construction uses the map idx List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PflagZ.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PflagZ.lean#L30-L32

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_5b.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSymmetricSpanHsymm
import Definitions.hex_b1.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenNumLinear
import Definitions.hex_bf.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleListPermInvariant
import Definitions.hex_71.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenNumProductExpansion
import Definitions.hex_e2.hex_de.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenNumLinearSubst
import Definitions.hex_50.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HsymmDualRootsTrivNumZero
import Definitions.hex_46.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HasExpansionOfMemSpan
import Definitions.hex_d4.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PflagZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pflag

theorem PositivityTheory.HtPt.Pflag.map_idxList {K : Type} {N : ℕ} (x : Fin N → K → ℤ) (α : Fin N → ℕ) :
    (idxList α).map x = rootList x α := by sorry
