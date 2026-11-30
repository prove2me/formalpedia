-- Prove2me | Theorems.hex_cf.hex_27.Thm_GlobalTheory_ClassSumUnfold_mem_conj_iff
-- name    : GlobalTheory.ClassSumUnfold.mem_conj_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:48:45.765781+00:00
-- url     : https://prove2.me/theorems/cf27d67f-59e4-5803-954c-bb558bac0c17
-- title:
--   Class Sum Unfold: mem conj iff
-- statement:
--   The Class Sum Unfold construction uses the mem conj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldDoubleCosetClassSumToSubgroup.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldDoubleCosetClassSumToSubgroup.lean#L56-L62

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_0e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldDoubleCosetClassSumToSubgroup
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
noncomputable section
open GlobalTheory GlobalTheory.ClassSumUnfold
open Function
variable {G H : Type} [Group G] [Group H]

theorem GlobalTheory.ClassSumUnfold.mem_conj_iff (K : Subgroup G) (x g : G) :
    g ∈ K.map (MulAut.conj x).toMonoidHom ↔ x⁻¹ * g * x ∈ K := by sorry
