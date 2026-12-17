-- Prove2me | Theorems.hex_bf.hex_0f.Thm_P2M_GlobalTheory_IwaPlace_UnimodNF_cA_mem_intAt__6e3fe05e8e8b
-- name    : P2M_GlobalTheory_IwaPlace_UnimodNF_cA_mem_intAt__6e3fe05e8e8b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:20:37.495306+00:00
-- url     : https://prove2.me/theorems/bf0f4642-670e-568f-8341-a9f4f406e0de
-- title:
--   P2 M Global Theory Iwa Place Unimod NF c A mem int At  6e3fe05e8e8b: P2 M Global Theory Iwa Place Unimod NF c A mem int At  6e3fe05e8e8b
-- statement:
--   The P2 M Global Theory Iwa Place Unimod NF c A mem int At  6e3fe05e8e8b construction uses the P2 M Global Theory Iwa Place Unimod NF c A mem int At  6e3fe05e8e8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnimodularHermitianCongrOneAtTamePlace.lean#L121-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnimodularHermitianCongrOneAtTamePlace.lean#L121-L122

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_44.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceComapUnitarySupported
import Definitions.hex_ee.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittLeviTransvectionMemCompactAtPlace
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_46.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralTraceIdempotentAtTamePlace
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqTransposeMulMapOfIdempotent
import Definitions.hex_49.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjFixedIntegralIsUnitOrIdemSubUnitStatement
import Definitions.hex_69.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormOfConjFixedUnitTamePlaceStatement
import Definitions.hex_c6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnimodularHermitianCongrOneAtTamePlace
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.UnimodNF
set_option synthInstance.maxHeartbeats 400000
variable {D : D7}

theorem P2M_GlobalTheory_IwaPlace_UnimodNF_cA_mem_intAt__6e3fe05e8e8b {v : Pl D} {a : AE D} (ha : a ∈ intAt D (· = v)) : cA D a ∈ intAt D (· = v) := by sorry

alias «GlobalTheory».«IwaPlace».«UnimodNF».«cA_mem_intAt'» := P2M_GlobalTheory_IwaPlace_UnimodNF_cA_mem_intAt__6e3fe05e8e8b
