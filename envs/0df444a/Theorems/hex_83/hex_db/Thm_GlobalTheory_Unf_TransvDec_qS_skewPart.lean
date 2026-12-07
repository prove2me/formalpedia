-- Prove2me | Theorems.hex_83.hex_db.Thm_GlobalTheory_Unf_TransvDec_qS_skewPart
-- name    : GlobalTheory.Unf.TransvDec.qS_skewPart
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:00:16.268486+00:00
-- url     : https://prove2.me/theorems/83db6213-d411-599f-a2d8-0a67cdcfe271
-- title:
--   Transv Dec: q S skew Part
-- statement:
--   The Transv Dec construction uses the q S skew Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryTransvectionEqLeviUnipotentProduct.lean#L83-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryTransvectionEqLeviUnipotentProduct.lean#L83-L90

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_78.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryTransvectionEqLeviUnipotentProduct
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.TransvDec
open GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction
variable {D : D7}

theorem GlobalTheory.Unf.TransvDec.qS_skewPart {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (A α γ : Mx D ρ 1) (T : HSp D) (x : Mx D T.rank ρ)
    (hx : x ⬝ A = 0) : d.qS T (skewPart A α γ) x = 0 := by sorry
