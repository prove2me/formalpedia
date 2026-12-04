-- Prove2me | Theorems.hex_d1.hex_68.Thm_GlobalTheory_Mem_ColAd_sm_one
-- name    : GlobalTheory.Mem.ColAd.sm_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:10:39.592843+00:00
-- url     : https://prove2.me/theorems/d1684c18-6abe-5f33-a1a3-b89172eea867
-- title:
--   Col Ad: sm one
-- statement:
--   The Col Ad construction uses the sm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemPrinCongOfSm.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemPrinCongOfSm.lean#L31-L33

import Mathlib
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_Mem_Col2_PtExist_mat_mulVec
import Theorems.hex_f7.hex_3f.Thm_GlobalTheory_Mem_Col2_PtExist_mat_symm_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep Matrix
open GlobalTheory.Mem.Col2.PtExist (mat mat_mulVec mat_symm_mul)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ColAd
variable {k Γ : Type} [Field k] [LinearOrderedCommGroupWithZero Γ] (v : Valuation k Γ) {n : ℕ}
variable {v} {γ δ : Γ} {A B : Matrix (Fin n) (Fin n) k}

theorem GlobalTheory.Mem.ColAd.sm_one : Sm v 1 (1 : Matrix (Fin n) (Fin n) k) := by sorry
