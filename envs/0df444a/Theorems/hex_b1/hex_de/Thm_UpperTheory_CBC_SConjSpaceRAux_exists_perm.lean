-- Prove2me | Theorems.hex_b1.hex_de.Thm_UpperTheory_CBC_SConjSpaceRAux_exists_perm
-- name    : UpperTheory.CBC.SConjSpaceRAux.exists_perm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:24:16.466936+00:00
-- url     : https://prove2.me/theorems/b1de2ff3-f47e-5352-ba6b-ad8ae7cfb546
-- title:
--   SConj Space RAux: exists perm
-- statement:
--   The SConj Space RAux construction uses the exists perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSpaceR.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSpaceR.lean#L47-L60

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_38.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSConjSpaceR
import Theorems.hex_b6.hex_9f.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_PF_exists_perm
import Theorems.hex_23.hex_af.Thm_GlobalTheory_BoxDetUnique_exists_perm
import Theorems.hex_e3.hex_c6.Thm_GlobalTheory_ConjPermutes_exists_perm
import Theorems.hex_79.hex_0c.Thm_GlobalTheory_GLm_ParCoset_exists_perm
import Theorems.hex_fc.hex_68.Thm_GlobalTheory_KaUnique_exists_perm
import Theorems.hex_09.hex_17.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_RankOneLeviIdentities_exists_perm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Topology Matrix
open scoped ContDiff RestrictedProduct
open UpperTheory UpperTheory.CBC UpperTheory.CBC.SConjSpaceRAux
open UpperTheory.V.TR
open GlobalTheory.CuspRep (Ad Af GA pFin sFin finGL ratGL cornerGL map_cornerGL_of_zero IsCuspidal ratN unip BlockIx pFin_finGL)
open GlobalTheory.BarPull (map_map_comm continuous_mapGL map_unip)

theorem UpperTheory.CBC.SConjSpaceRAux.exists_perm {ι : Type} [Finite ι] (t : (ι → ℝ) →+* (ι → ℝ)) (ht : Function.Surjective t) :
    ∃ p : ι ≃ ι, ∀ x i, t x i = x (p i) := by sorry
