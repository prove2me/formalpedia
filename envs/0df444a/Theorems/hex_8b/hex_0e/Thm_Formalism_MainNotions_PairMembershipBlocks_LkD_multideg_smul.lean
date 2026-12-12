-- Prove2me | Theorems.hex_8b.hex_0e.Thm_Formalism_MainNotions_PairMembershipBlocks_LkD_multideg_smul
-- name    : Formalism.MainNotions.PairMembershipBlocks.LkD.multideg_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T08:52:28.085721+00:00
-- url     : https://prove2.me/theorems/8b0ef713-b00c-5d97-bfbf-03edf4d087df
-- title:
--   Lk D: multideg smul
-- statement:
--   The Lk D construction uses the multideg smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/MultidegSingle.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/MultidegSingle.lean#L25-L26

import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_47.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_FrRevInj
import Definitions.hex_2d.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_MultidegSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.TraceSpectra
open Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.PairMembershipBlocks.LkD
variable {ι : Type*} {n : ℕ}

theorem Formalism.MainNotions.PairMembershipBlocks.LkD.multideg_smul (k : ℕ) (a : ι × Fin n →₀ ℕ) (x : ι) : multideg (k • a) x = k * multideg a x := by sorry
