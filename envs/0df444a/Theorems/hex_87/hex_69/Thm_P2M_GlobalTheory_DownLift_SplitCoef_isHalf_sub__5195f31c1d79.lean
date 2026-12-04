-- Prove2me | Theorems.hex_87.hex_69.Thm_P2M_GlobalTheory_DownLift_SplitCoef_isHalf_sub__5195f31c1d79
-- name    : P2M_GlobalTheory_DownLift_SplitCoef_isHalf_sub__5195f31c1d79
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:54:33.403302+00:00
-- url     : https://prove2.me/theorems/8769677a-d188-5f2d-bdbc-9d4586a18adc
-- title:
--   P2 M Global Theory Down Lift Split Coef is Half sub  5195f31c1d79: P2 M Global Theory Down Lift Split Coef is Half sub  5195f31c1d79
-- statement:
--   The P2 M Global Theory Down Lift Split Coef is Half sub  5195f31c1d79 construction uses the P2 M Global Theory Down Lift Split Coef is Half sub  5195f31c1d79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchwartzBruhatConjHalfLocallyConstantCompactSupp.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchwartzBruhatConjHalfLocallyConstantCompactSupp.lean#L23-L24

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_48.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameAdjointChartBijectiveConjugateHalfStatement
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_1e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchwartzBruhatConjHalfLocallyConstantCompactSupp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitCoef
variable {D : D7}

theorem P2M_GlobalTheory_DownLift_SplitCoef_isHalf_sub__5195f31c1d79 {m n : ℕ} {e : AE D} {u v : Mx D m n} (hu : IsHalf e u) (hv : IsHalf e v) : IsHalf e (u - v) := by sorry

alias «GlobalTheory».«DownLift».«SplitCoef».«isHalf_sub'» := P2M_GlobalTheory_DownLift_SplitCoef_isHalf_sub__5195f31c1d79
