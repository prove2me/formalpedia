-- Prove2me | Theorems.hex_69.hex_bc.Thm_PositivityTheory_ThKR_theoremK_head2_of_mod
-- name    : PositivityTheory.ThKR.theoremK_head2_of_mod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:53:27.636696+00:00
-- url     : https://prove2.me/theorems/69bc7214-441e-5857-9033-7d13cc3590d2
-- title:
--   Th KR: theorem K head2 of mod
-- statement:
--   The Th KR construction uses the theorem K head2 of mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/FiniteClosure/TheoremKOfMod.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/FiniteClosure/TheoremKOfMod.lean#L14-L20

import Definitions.hex_1f.hex_e5.Def_Development_WeilBound_ThetaLifts_SphericalSplitting_SphSplitGeo
import Definitions.hex_90.hex_90.Def_Development_WeilBound_ThetaLifts_SphericalLattices_TheoremKSphOf
import Definitions.hex_3e.hex_24.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweDuality
import Definitions.hex_06.hex_bc.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunTop
import Definitions.hex_29.hex_84.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ModSt2
import Definitions.hex_b6.hex_e2.Def_Development_WeilBound_ThetaLifts_SphericalLattices_BelowIffRows
import Definitions.hex_b2.hex_71.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_PublishedTheoremStatements_SiegelSetUnitaryHolds
import Definitions.hex_02.hex_ee.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinNarrowness_BernsteinClosure_RamifiedMultiplicityOne
import Definitions.hex_43.hex_d6.Def_Development_WeilBound_ThetaLifts_Reductions_FiniteClosure_TheoremKOfMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.ThKR
open PositivityTheory.Sph GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels

theorem PositivityTheory.ThKR.theoremK_head2_of_mod (hM : PositivityTheory.Sph.ModSt) (h11 : GlobalTheory.ThK.Dbl.EisBL) (h12 : GlobalTheory.ThK.Dbl.SiegelWeilStd) :
    ThetaIntegralsAgree ∧ LocalMatching := by sorry
