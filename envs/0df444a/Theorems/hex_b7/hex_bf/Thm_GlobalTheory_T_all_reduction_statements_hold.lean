-- Prove2me | Theorems.hex_b7.hex_bf.Thm_GlobalTheory_T_all_reduction_statements_hold
-- name    : GlobalTheory.T.all_reduction_statements_hold
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T09:15:05.928152+00:00
-- url     : https://prove2.me/theorems/b7bfe085-b672-5e60-92cd-cae98c2d2b00
-- title:
--   T: all reduction statements hold
-- statement:
--   The T construction uses the all reduction statements hold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AllReductionStatementsHoldStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AllReductionStatementsHoldStatement.lean#L14-L15

import Mathlib
import Definitions.hex_5b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AllReductionStatementsHold
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_23.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultW
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_7b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AllReductionStatementsHoldStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.all_reduction_statements_hold : GlobalTheory.Published.CasselmanWallach → GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.WeilRepresentationUnitaryPair → GlobalTheory.Published.DiscreteSeriesExists → GlobalTheory.Published.DiscreteSeriesUpqUnique → HypH → PrN → SerN → ∀ hL : GlobalTheory.Published.LocalLanglandsGL, ArchCmp hL → PtSt hL → SA hL ∧ SMt ∧ SRat hL ∧ SCusp hL ∧ SettingsFormsExist hL ∧ SeriesExist hL ∧ SB2 hL ∧ SC hL ∧ SFin hL ∧ ∀ cDep : ℝ, SettingsFormsExistList hL cDep ∧ SeriesExistList hL cDep ∧ ModuliPointsExistList hL cDep ∧ SFinl hL cDep := by sorry
