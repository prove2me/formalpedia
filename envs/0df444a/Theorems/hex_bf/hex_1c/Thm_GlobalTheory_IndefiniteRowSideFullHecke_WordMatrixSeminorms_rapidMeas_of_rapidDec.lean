-- Prove2me | Theorems.hex_bf.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_rapidMeas_of_rapidDec
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms.rapidMeas_of_rapidDec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:06.711591+00:00
-- url     : https://prove2.me/theorems/bf1c2dfa-9dc6-50cd-9ad3-91a127692a3b
-- title:
--   Word Matrix Seminorms: rapid Meas of rapid Dec
-- statement:
--   The Word Matrix Seminorms construction uses the rapid Meas of rapid Dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ThetaAbsoluteSum.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ThetaAbsoluteSum.lean#L91-L92

import Mathlib
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField
open GlobalTheory.MixModel GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms
variable {D : D7}
variable {S T : HSp D}

theorem GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms.rapidMeas_of_rapidDec {G : GA D T → ℂ} (h : RapidDec T G) : RapidMeas T G := by sorry
