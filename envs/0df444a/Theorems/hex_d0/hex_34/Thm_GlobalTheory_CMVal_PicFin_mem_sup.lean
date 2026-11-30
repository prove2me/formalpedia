-- Prove2me | Theorems.hex_d0.hex_34.Thm_GlobalTheory_CMVal_PicFin_mem_sup
-- name    : GlobalTheory.CMVal.PicFin.mem_sup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:55:43.881081+00:00
-- url     : https://prove2.me/theorems/d03455a7-c6e9-5fe8-a06d-1ac9b912ba0e
-- title:
--   Pic Fin: mem sup
-- statement:
--   The Pic Fin construction uses the mem sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRingClassGroupOfConductorNeZero.lean#L58-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRingClassGroupOfConductorNeZero.lean#L58-L71

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.PicFin
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CMVal.PicFin.mem_sup {a : (Af E)ˣ} {x : E} (hx : GlobalTheory.Idele.idealOf a = FractionalIdeal.spanSingleton (𝓞 E)⁰ x) :
    a ∈ ((intR E).toSubmonoid.units ⊔ princ : Subgroup (Af E)ˣ) := by sorry
