-- Prove2me | Theorems.hex_cb.hex_a5.Thm_LateralTheory_EtaleTrace_tateTwistSection_constantOnPoints_of_connLoc_lift
-- name    : LateralTheory.EtaleTrace.tateTwistSection_constantOnPoints_of_connLoc_lift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:41:12.168806+00:00
-- url     : https://prove2.me/theorems/cba5c8bc-6285-586b-a85f-304d7751e340
-- title:
--   Etale Trace: tate Twist Section constant On Points of conn Loc lift
-- statement:
--   The Etale Trace construction uses the tate Twist Section constant On Points of conn Loc lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TateTwistSectionConstantOnPointsOfTwLocPtCov.lean#L100-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TateTwistSectionConstantOnPointsOfTwLocPtCov.lean#L100-L158

import Definitions.hex_40.hex_56.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionConstantOnPointsOfConnected
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Definitions.hex_7f.hex_0f.Def_Development_EtaleCohomology_EtaleTrace_TateTwistSectionConstantOnPointsOfTwLocPtCov
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.tateTwistSection_constantOnPoints_of_connLoc_lift (hT : LateralTheory.EtaleFoundations.CongruenceLocalDecomposition.TwLoc) (hL : ConnLoc) (hP : PtLift) : EtaleTateTwistSectionConstantOnPointsOfConnectedProper := by sorry
