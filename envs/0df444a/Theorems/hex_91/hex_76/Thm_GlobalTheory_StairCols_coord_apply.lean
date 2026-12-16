-- Prove2me | Theorems.hex_91.hex_76.Thm_GlobalTheory_StairCols_coord_apply
-- name    : GlobalTheory.StairCols.coord_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:02:09.003204+00:00
-- url     : https://prove2.me/theorems/91760348-7a7e-5456-bec6-fb9792405d26
-- title:
--   Stair Cols: coord apply
-- statement:
--   The Stair Cols construction uses the coord apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeColumnsOffFiniteSet.lean#L76-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeColumnsOffFiniteSet.lean#L76-L89

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Definitions.hex_72.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HkSplit
import Definitions.hex_d6.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeColumnsOffFiniteSet
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_c2.hex_aa.Thm_GlobalTheory_SeeSaw_idV_mono
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.FinPl (latMul colMul)
open GlobalTheory.SeeSaw (idV idV_mono)
open GlobalTheory GlobalTheory.StairCols
variable {D : D7}

theorem GlobalTheory.StairCols.coord_apply {A B : HSp D} {c : ℕ} {ε : D.host.E} (d : HermitianOrthogonalExtensionData A B c ε) (p : Fin c) (l : Fin B.rank → D.host.E)
    (h0 : ∀ i, ∑ k, l k * frameMat B A d.ι k i = 0) (h1 : ∀ q, ∑ k, l k * d.a k q = if q = p then 1 else 0)
    (z : Fin A.rank → D.host.E) (u : Fin c → D.host.E) :
    ∑ k, l k * (frameMat B A d.ι *ᵥ z + d.a *ᵥ u) k = u p := by sorry
