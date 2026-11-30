-- Prove2me | Theorems.hex_75.hex_0b.Thm_GlobalTheory_UnitLemma_ClFin_finite_quot
-- name    : GlobalTheory.UnitLemma.ClFin.finite_quot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:14:09.543131+00:00
-- url     : https://prove2.me/theorems/750b2692-75b4-525b-b2db-b95144d1c43d
-- title:
--   Cl Fin: finite quot
-- statement:
--   The Cl Fin construction uses the finite quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesOfSeparableCharPoly.lean#L49-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesOfSeparableCharPoly.lean#L49-L122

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

theorem GlobalTheory.UnitLemma.ClFin.finite_quot (hsq : Finite (B.Aˣ ⧸ (powMonoidHom 2 : B.Aˣ →* B.Aˣ).range))
    (hmu : Set.Finite {x : B.A | x ^ 2 = 1}) : Finite (fixG B ⧸ (normHom B).range) := by sorry
