-- Prove2me | Theorems.hex_bc.hex_04.Thm_GlobalTheory_LenUnitPow_lenUnit_quot_unit_mul_pow
-- name    : GlobalTheory.LenUnitPow.lenUnit_quot_unit_mul_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:28:07.10322+00:00
-- url     : https://prove2.me/theorems/bc041e7f-2599-59e0-8f06-45e11ebd174e
-- title:
--   Len Unit Pow: len Unit quot unit mul pow
-- statement:
--   The Len Unit Pow construction uses the len Unit quot unit mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LenUnitQuotientPrimePowEqExponent.lean#L42-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LenUnitQuotientPrimePowEqExponent.lean#L42-L58

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenUnitQuotientPrimePowEqExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
open GlobalTheory GlobalTheory.LenUnitPow
variable (l : ℕ) [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]

theorem GlobalTheory.LenUnitPow.lenUnit_quot_unit_mul_pow (w : Oˣ) (m : ℕ) :
    lenUnit (O := O) l (O ⧸ Ideal.span {(w : O) * (l : O) ^ m}) = (m : ℚ) := by sorry
