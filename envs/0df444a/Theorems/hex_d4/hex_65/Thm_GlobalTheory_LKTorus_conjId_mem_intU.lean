-- Prove2me | Theorems.hex_d4.hex_65.Thm_GlobalTheory_LKTorus_conjId_mem_intU
-- name    : GlobalTheory.LKTorus.conjId_mem_intU
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:05:49.737694+00:00
-- url     : https://prove2.me/theorems/d465d879-be07-5d42-a718-23a379d051e3
-- title:
--   LKTorus: conj Id mem int U
-- statement:
--   The LKTorus construction uses the conj Id mem int U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdFMapAlgebraMap.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdFMapAlgebraMap.lean#L67-L71

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdFMapAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open GlobalTheory GlobalTheory.LKTorus
variable (L : Type) [Field L] [NumberField L]

theorem GlobalTheory.LKTorus.conjId_mem_intU (c : L →ₐ[ℚ] L) {k : (AfE ℚ L)ˣ} (hk : k ∈ intU ℚ L) : conjId c k ∈ intU ℚ L := by sorry
