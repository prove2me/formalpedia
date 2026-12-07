-- Prove2me | Theorems.hex_d1.hex_aa.Thm_GlobalTheory_Unf_TransvDec_wittCoreColumns_transvectionLeviProduct
-- name    : GlobalTheory.Unf.TransvDec.wittCoreColumns_transvectionLeviProduct
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T20:59:28.951653+00:00
-- url     : https://prove2.me/theorems/d1aab51b-44a2-5da9-bd0b-1605edd159b2
-- title:
--   Transv Dec: witt Core Columns transvection Levi Product
-- statement:
--   The Transv Dec construction uses the witt Core Columns transvection Levi Product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryTransvectionEqLeviUnipotentProduct.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryTransvectionEqLeviUnipotentProduct.lean#L101-L105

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
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) {A α γ : Mx D ρ 1} {β : Mx D S₀.rank 1} (h : adj γ ⬝ A = 0)

theorem GlobalTheory.Unf.TransvDec.wittCoreColumns_transvectionLeviProduct (s : Mx D 1 S₀.rank) (c : skewA D ρ) :
    mt S (d.levi (unip A γ h) * d.nB (A ⬝ s) * d.nC c) ⬝ d.j0 = d.j0 + d.jX ⬝ (A ⬝ s) := by sorry
