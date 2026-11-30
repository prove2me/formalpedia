-- Prove2me | Theorems.hex_62.hex_6c.Thm_GlobalTheory_CMVal_PicFin_finite_quot
-- name    : GlobalTheory.CMVal.PicFin.finite_quot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:56:41.508931+00:00
-- url     : https://prove2.me/theorems/626c641c-47b9-5a9e-ac33-c43c902c39e8
-- title:
--   Pic Fin: finite quot
-- statement:
--   The Pic Fin construction uses the finite quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRingClassGroupOfConductorNeZero.lean#L35-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRingClassGroupOfConductorNeZero.lean#L35-L52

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

theorem GlobalTheory.CMVal.PicFin.finite_quot {N : ℕ} (hN : N ≠ 0) : Finite (intR E ⧸ Ideal.span {(N : intR E)}) := by sorry
