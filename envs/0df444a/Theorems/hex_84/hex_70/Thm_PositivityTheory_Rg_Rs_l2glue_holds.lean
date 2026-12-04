-- Prove2me | Theorems.hex_84.hex_70.Thm_PositivityTheory_Rg_Rs_l2glue_holds
-- name    : PositivityTheory.Rg.Rs.l2glue_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:41:49.453316+00:00
-- url     : https://prove2.me/theorems/8470dba3-0030-56ae-87e0-16e86ee51267
-- title:
--   Rs: l2glue holds
-- statement:
--   The Rs construction uses the l2glue holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/L2Gluing/IntegralLeToReal.lean#L122-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/L2Gluing/IntegralLeToReal.lean#L122-L188

import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_82.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralEnormSqLe
import Definitions.hex_fc.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoSetLIntegralDiffCompactCovering
import Definitions.hex_9c.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNormSqLeToRealLintegralEnormSq
import Definitions.hex_4e.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeMulFundamentalDomainDiff
import Definitions.hex_94.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountableSubgroupClosure
import Definitions.hex_d2.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2Gluing_IntegralLeToReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open scoped ENNReal
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs

theorem PositivityTheory.Rg.Rs.l2glue_holds : An.L2DecayOfCountEscape := by sorry
