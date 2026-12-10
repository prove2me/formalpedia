-- Prove2me | Theorems.hex_da.hex_e2.Thm_GlobalTheory_T_seeSawTuple_kernelBack_of_classKernelData
-- name    : GlobalTheory.T.seeSawTuple_kernelBack_of_classKernelData
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T00:35:41.889674+00:00
-- url     : https://prove2.me/theorems/dae216bf-1c55-53f3-9dd0-162aad4c5c26
-- title:
--   T: see Saw Tuple kernel Back of class Kernel Data
-- statement:
--   The T construction uses the see Saw Tuple kernel Back of class Kernel Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawTupleKernelBackOfClassKernelDataStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawTupleKernelBackOfClassKernelDataStatement.lean#L10-L11

import Mathlib
import Definitions.hex_75.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawTupleKernelBackOfClassKernelData
import Definitions.hex_6c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnFramesRdApply
import Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
import Definitions.hex_3e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawTupleKernelBackOfClassKernelDataStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.seeSawTuple_kernelBack_of_classKernelData : ∀ (D : D7) (c : Comm D) (t : Tup c) (ρ : RealD c) (A : ClsK ρ t), c.Is → t.Is → ρ.Is → A.Is → (∀ j, j < D.R.m → t.cK j ≠ 0) → t.KBack := by sorry
