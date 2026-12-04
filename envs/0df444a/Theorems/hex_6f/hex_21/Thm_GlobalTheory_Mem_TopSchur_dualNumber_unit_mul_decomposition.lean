-- Prove2me | Theorems.hex_6f.hex_21.Thm_GlobalTheory_Mem_TopSchur_dualNumber_unit_mul_decomposition
-- name    : GlobalTheory.Mem.TopSchur.dualNumber_unit_mul_decomposition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:08:49.97539+00:00
-- url     : https://prove2.me/theorems/6f21d321-d383-5b8e-bb77-18d6aa1512cb
-- title:
--   Top Schur: dual Number unit mul decomposition
-- statement:
--   The Top Schur construction uses the dual Number unit mul decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SchurOrthogonalityDimPairingEqInner.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SchurOrthogonalityDimPairingEqInner.lean#L48-L50

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_bc.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfoldingSchurOrthogonalityDefiniteCoefficientsStatement
import Definitions.hex_2a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RieszVectorsPureTensorsInnerEqProdStatement
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankCoefficientSpaceEqProdRealModelsStatement
import Definitions.hex_d4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurOrthogonalityDimPairingEqInner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TopSchur

theorem GlobalTheory.Mem.TopSchur.dualNumber_unit_mul_decomposition {P c d x : ℂ} (hP : P = d) (hc : c = x / d) (hd : d ≠ 0) : P * c = x := by sorry
