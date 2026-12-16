-- Prove2me | Theorems.hex_aa.hex_ee.Thm_P2M_ResidueKilled_Tr_ext_mul__c4ca2bd3744a
-- name    : P2M_ResidueKilled_Tr_ext_mul__c4ca2bd3744a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T16:08:18.17705+00:00
-- url     : https://prove2.me/theorems/aaee5791-b61b-5ba7-b434-29a2985f8d59
-- title:
--   P2 M Residue Killed Tr ext mul  c4ca2bd3744a: P2 M Residue Killed Tr ext mul  c4ca2bd3744a
-- statement:
--   The P2 M Residue Killed Tr ext mul  c4ca2bd3744a construction uses the P2 M Residue Killed Tr ext mul  c4ca2bd3744a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinContinuation/EisensteinChartSplitting/PositiveSumGrowth/AbsAPos.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinContinuation/EisensteinChartSplitting/PositiveSumGrowth/AbsAPos.lean#L19-L31

import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_62.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__ExistsNotEisContinues_c582e5c24844cc0f
import Definitions.hex_dd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuesWithModerateGrowthShiftTranslatePowStatement
import Definitions.hex_dd.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SphericalSiegelEisensteinModerateGrowthConvergenStatement
import Definitions.hex_80.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictsToQuadraticSignPowOfRestrictsToQuadrati
import Definitions.hex_de.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeterssonAdjointHeckeOperatorEqDualLabel
import Definitions.hex_0a.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_PositiveSumGrowth_GrowPf
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_bd.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_PositiveSumGrowth_AbsAPos
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.AutomorphicL2Unitary
open PositivityTheory.RgEis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ResidueKilled ResidueKilled.Tr

theorem P2M_ResidueKilled_Tr_ext_mul__c4ca2bd3744a {G : Type} [Group G] (K P : Subgroup G) (f : G → ℝ) (hadd : ∀ p ∈ P, ∀ q ∈ P, f (p * q) = f p + f q)
    (h0 : ∀ r ∈ P, r ∈ K → f r = 0) {p k : G} (hp : p ∈ P) (hk : k ∈ K) : ext K P f (p * k) = f p := by sorry

alias «ResidueKilled».«Tr».«ext_mul'» := P2M_ResidueKilled_Tr_ext_mul__c4ca2bd3744a
