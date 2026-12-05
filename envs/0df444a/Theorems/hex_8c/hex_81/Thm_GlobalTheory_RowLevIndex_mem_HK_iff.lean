-- Prove2me | Theorems.hex_8c.hex_81.Thm_GlobalTheory_RowLevIndex_mem_HK_iff
-- name    : GlobalTheory.RowLevIndex.mem_HK_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:43:29.73646+00:00
-- url     : https://prove2.me/theorems/8c81084c-fa0c-5605-8204-f19d6c29bfc4
-- title:
--   Row Lev Index: mem HK iff
-- statement:
--   The Row Lev Index construction uses the mem HK iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowLevelPrincipalFirstBlockIndexEqCard.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowLevelPrincipalFirstBlockIndexEqCard.lean#L32-L39

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_5a.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowLevelPrincipalFirstBlockIndexEqCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Matrix
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.RowLevIndex
variable {κ : Type} [CommRing κ]

theorem GlobalTheory.RowLevIndex.mem_HK_iff {n r : ℕ} (h : r ≤ n) (bl : List ℕ) (M : GL (Fin n) κ) (hM : M ∈ blockUT n κ r bl) :
    M ∈ HK n κ r bl ↔ blk0 n κ h bl ⟨M, hM⟩ = 1 := by sorry
