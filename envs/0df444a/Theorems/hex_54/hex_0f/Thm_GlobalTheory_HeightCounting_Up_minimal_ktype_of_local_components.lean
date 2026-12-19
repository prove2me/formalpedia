-- Prove2me | Theorems.hex_54.hex_0f.Thm_GlobalTheory_HeightCounting_Up_minimal_ktype_of_local_components
-- name    : GlobalTheory.HeightCounting.Up.minimal_ktype_of_local_components
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:41:46.955755+00:00
-- url     : https://prove2.me/theorems/540fa12c-768e-5fc9-9ee6-6db37dc17a0d
-- title:
--   Up: minimal ktype of local components
-- statement:
--   The Up construction uses the minimal ktype of local components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/MinimalKtypeOfLocalComponents.lean#L21-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/MinimalKtypeOfLocalComponents.lean#L21-L46

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_66.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BareStatementOfDiscreteSeries
import Definitions.hex_02.hex_bb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_PublishedInputsThirdLayer
import Definitions.hex_04.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BareStatementOfDiscreteSeriesStatement
import Definitions.hex_c5.hex_10.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_MinimalKtypeOfLocalComponents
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice GlobalTheory.Mem.R3.Rw.Bare
set_option maxHeartbeats 4000000

theorem GlobalTheory.HeightCounting.Up.minimal_ktype_of_local_components : _root_.GlobalTheory.HeightCounting.Up.PublishedInputsThirdLayer → GlobalTheory.Published.DiscreteSeriesExists → BareK := by sorry
