-- Prove2me | Theorems.hex_72.hex_ae.Thm_GlobalTheory_UnitaryClasses_BaseChangeSign_mem_ker_map
-- name    : GlobalTheory.UnitaryClasses.BaseChangeSign.mem_ker_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:08:50.385993+00:00
-- url     : https://prove2.me/theorems/72ae4ce0-e973-5e69-a353-28e3ee44666d
-- title:
--   Base Change Sign: mem ker map
-- statement:
--   The Base Change Sign construction uses the mem ker map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramKernelSignNonsplitBaseChangeEq.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramKernelSignNonsplitBaseChangeEq.lean#L59-L63

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramKernelSignNonsplitBaseChangeEq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.UnitaryClasses GlobalTheory.UnitaryClasses.BaseChangeSign
variable {K L : Type} [Field K] [Field L] (φ : K →+* L) {n : ℕ}

theorem GlobalTheory.UnitaryClasses.BaseChangeSign.mem_ker_map {A : Matrix (Fin n) (Fin n) K} {x : Fin n → K} (hx : x ∈ LinearMap.ker (Matrix.toLin' A)) :
    (φ ∘ x) ∈ LinearMap.ker (Matrix.toLin' (A.map φ)) := by sorry
