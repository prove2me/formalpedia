-- Prove2me | Theorems.hex_b9.hex_97.Thm_GlobalTheory_CompanionTheory_OmLoc_sq_incl_eq
-- name    : GlobalTheory.CompanionTheory.OmLoc.sq_incl_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:33:03.457303+00:00
-- url     : https://prove2.me/theorems/b997b183-e71f-5c11-ae1b-3a5d62bd6aeb
-- title:
--   Om Loc: sq incl eq
-- statement:
--   The Om Loc construction uses the sq incl eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedRestrictPullBijective.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedRestrictPullBijective.lean#L19-L27

import Mathlib
import Definitions.hex_45.hex_e2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HodgeC
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictPullBijectiveOfForall
import Definitions.hex_21.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedRestrictPullBijective
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OmLoc
open Pb

theorem GlobalTheory.CompanionTheory.OmLoc.sq_incl_eq {b : Base} {L : b.Fun} {Q Q' : ObjectProperty (Thick L)} (h : Q' ≤ Q) (r r' : ℤ) :
    (incl h).sq (incl_fil h r) (incl_fil h r') =
      (CH.Mor.restrict (sq (sFil Q r) (sFil Q r')) (ObjectProperty.ιOfLE h) :) := by sorry
