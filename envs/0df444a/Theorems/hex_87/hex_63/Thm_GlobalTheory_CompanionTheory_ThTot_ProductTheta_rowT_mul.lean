-- Prove2me | Theorems.hex_87.hex_63.Thm_GlobalTheory_CompanionTheory_ThTot_ProductTheta_rowT_mul
-- name    : GlobalTheory.CompanionTheory.ThTot.ProductTheta.rowT_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:19:39.118259+00:00
-- url     : https://prove2.me/theorems/87635c30-acd5-5d49-b702-6ff34b872919
-- title:
--   Product Theta: row T mul
-- statement:
--   The Product Theta construction uses the row T mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductThetaOfSchwartzTensor.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductThetaOfSchwartzTensor.lean#L52-L53

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_9d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductThetaOfSchwartzTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
open GlobalTheory.CompanionTheory.ThTot
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.ProductTheta
variable {D : D7} {r s p : ℕ}

theorem GlobalTheory.CompanionTheory.ThTot.ProductTheta.rowT_mul (y : Mx D (r + s) p) (a : Mx D p p) :
    rowT (HMul.hMul y a : Mx D (r + s) p) = (HMul.hMul (rowT y) a : Mx D r p) := by sorry
