-- Prove2me | Theorems.hex_a5.hex_cb.Thm_GlobalTheory_LKTorus_idF_mem_intU
-- name    : GlobalTheory.LKTorus.idF_mem_intU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:05:55.051706+00:00
-- url     : https://prove2.me/theorems/a5cb87b8-277c-542c-8f19-f7099112ec54
-- title:
--   LKTorus: id F mem int U
-- statement:
--   The LKTorus construction uses the id F mem int U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdFMapAlgebraMap.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdFMapAlgebraMap.lean#L73-L78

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

theorem GlobalTheory.LKTorus.idF_mem_intU {u : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ} (hu : (u : FiniteAdeleRing (𝓞 ℚ) ℚ) ∈ intAd ℚ)
    (hu' : ((u⁻¹ : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : FiniteAdeleRing (𝓞 ℚ) ℚ) ∈ intAd ℚ) : idF ℚ L u ∈ intU ℚ L := by sorry
