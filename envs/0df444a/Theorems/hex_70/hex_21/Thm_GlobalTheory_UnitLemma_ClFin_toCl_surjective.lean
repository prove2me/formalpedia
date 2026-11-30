-- Prove2me | Theorems.hex_70.hex_21.Thm_GlobalTheory_UnitLemma_ClFin_toCl_surjective
-- name    : GlobalTheory.UnitLemma.ClFin.toCl_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:14:09.611389+00:00
-- url     : https://prove2.me/theorems/7021aa80-cac7-5611-bac3-d0c79e0b36b0
-- title:
--   Cl Fin: to Cl surjective
-- statement:
--   The Cl Fin construction uses the to Cl surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesOfSeparableCharPoly.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesOfSeparableCharPoly.lean#L137-L140

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_ad.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteUnitsModSquaresOfUnramifiedQuadraticStatement
import Definitions.hex_e6.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitsModSqFiniteOfFieldsStatement
import Definitions.hex_34.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSqEqOneOfFiniteAlgebraStatement
import Definitions.hex_2d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesOfSeparableCharPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.ClFin
variable {K : UQ} (B : InvAlg K)

theorem GlobalTheory.UnitLemma.ClFin.toCl_surjective : Function.Surjective (toCl B) := by sorry
