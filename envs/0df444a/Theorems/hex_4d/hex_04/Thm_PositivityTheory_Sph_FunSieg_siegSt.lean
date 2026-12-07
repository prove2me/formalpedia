-- Prove2me | Theorems.hex_4d.hex_04.Thm_PositivityTheory_Sph_FunSieg_siegSt
-- name    : PositivityTheory.Sph.FunSieg.siegSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:02:05.573341+00:00
-- url     : https://prove2.me/theorems/4d04786d-4d5a-5667-a3e1-8aa13fd918aa
-- title:
--   Fun Sieg: sieg St
-- statement:
--   The Fun Sieg construction uses the sieg St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunSieg.lean#L30-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunSieg.lean#L30-L60

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_81.hex_98.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTriple
import Definitions.hex_11.hex_e8.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SiegelTransport
import Definitions.hex_ea.hex_9e.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locpair
import Definitions.hex_af.hex_77.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunSieg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
  PositivityTheory.ThK.PT
open PositivityTheory.Sph.FunSieg
attribute [local instance] GlobalTheory.LocalData.complRel
attribute [local instance] PositivityTheory.Sph.FunSieg.locField
attribute [local instance] PositivityTheory.Sph.FunSieg.charZeroFv
attribute [local instance] PositivityTheory.Sph.FunSieg.invTwoFv
attribute [local instance] PositivityTheory.Sph.FunSieg.modTopEv

theorem PositivityTheory.Sph.FunSieg.siegSt : SiegSt := by sorry
