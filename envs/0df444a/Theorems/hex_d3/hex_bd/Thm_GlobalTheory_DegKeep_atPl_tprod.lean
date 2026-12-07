-- Prove2me | Theorems.hex_d3.hex_bd.Thm_GlobalTheory_DegKeep_atPl_tprod
-- name    : GlobalTheory.DegKeep.atPl_tprod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:43:25.808202+00:00
-- url     : https://prove2.me/theorems/d3bd0168-2317-569a-973a-a85b4a88474d
-- title:
--   Deg Keep: at Pl tprod
-- statement:
--   The Deg Keep construction uses the at Pl tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemTensSpanOfKilled.lean#L82-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemTensSpanOfKilled.lean#L82-L89

import Mathlib
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Definitions.hex_be.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentInvariant
import Definitions.hex_27.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarmonicHighestWeight
import Definitions.hex_2c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRoot
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_61.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensSpanOfKilled
import Theorems.hex_8a.hex_e4.Thm_GlobalTheory_FockVac_atPl_tprod
import Theorems.hex_df.hex_7a.Thm_GlobalTheory_RealLift_DConst_atPl_tprod
import Theorems.hex_33.hex_4b.Thm_GlobalTheory_RealLift_PolRangePf_atPl_tprod
import Theorems.hex_de.hex_ba.Thm_GlobalTheory_RealLift_atPl_tprod
import Theorems.hex_4a.hex_22.Thm_GlobalTheory_TensIrr_atPl_tprod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.RealLift GlobalTheory.KFixIrr GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.DegKeep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.DegKeep.atPl_tprod (w : ι) (L : Module.End ℂ V) (f : ι → V) :
    atPl (V := fun _ : ι => V) w L (PiTensorProduct.tprod ℂ f) = PiTensorProduct.tprod ℂ (Function.update f w (L (f w))) := by sorry
