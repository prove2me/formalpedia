-- Prove2me | Theorems.hex_a7.hex_15.Thm_P2M_GlobalTheory_LastStepParam_sub_mono__1d189ce074e3
-- name    : P2M_GlobalTheory_LastStepParam_sub_mono__1d189ce074e3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:34:49.370532+00:00
-- url     : https://prove2.me/theorems/a7155317-bce8-592d-a1d8-3b45efc9eccd
-- title:
--   P2 M Global Theory Last Step Param sub mono  1d189ce074e3: P2 M Global Theory Last Step Param sub mono  1d189ce074e3
-- statement:
--   The P2 M Global Theory Last Step Param sub mono  1d189ce074e3 construction uses the P2 M Global Theory Last Step Param sub mono  1d189ce074e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LastStepParametersPartitionExtendedByZeros.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LastStepParametersPartitionExtendedByZeros.lean#L35-L42

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZeros
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LastStepParam

theorem P2M_GlobalTheory_LastStepParam_sub_mono__1d189ce074e3 {n : ℕ} {z : Fin n → ℤ} (hz : StrictMono z) {a b : Fin n} (h : (a : ℕ) ≤ b) :
    z a - (a : ℕ) ≤ z b - (b : ℕ) := by sorry

alias «GlobalTheory».«LastStepParam».«sub_mono'» := P2M_GlobalTheory_LastStepParam_sub_mono__1d189ce074e3
