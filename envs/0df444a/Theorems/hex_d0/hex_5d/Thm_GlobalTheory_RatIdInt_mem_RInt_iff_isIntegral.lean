-- Prove2me | Theorems.hex_d0.hex_5d.Thm_GlobalTheory_RatIdInt_mem_RInt_iff_isIntegral
-- name    : GlobalTheory.RatIdInt.mem_RInt_iff_isIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:41:52.518841+00:00
-- url     : https://prove2.me/theorems/d05d6a15-4192-5f26-a03f-fd14480c46e3
-- title:
--   Rat Id Int: mem RInt iff is Integral
-- statement:
--   The Rat Id Int construction uses the mem RInt iff is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalIdeleIntegralIffUnit.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalIdeleIntegralIffUnit.lean#L8-L24

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ff.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalIdeleIntegralIffUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open GlobalTheory GlobalTheory.RatIdInt

theorem GlobalTheory.RatIdInt.mem_RInt_iff_isIntegral (L : Type) [Field L] [NumberField L] (x : L) :
    (x ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ RInt ℚ L ↔ IsIntegral ℤ x := by sorry
