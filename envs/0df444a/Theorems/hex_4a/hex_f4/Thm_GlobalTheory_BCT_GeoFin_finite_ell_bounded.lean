-- Prove2me | Theorems.hex_4a.hex_f4.Thm_GlobalTheory_BCT_GeoFin_finite_ell_bounded
-- name    : GlobalTheory.BCT.GeoFin.finite_ell_bounded
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:56:38.277032+00:00
-- url     : https://prove2.me/theorems/4af4d418-edb0-5cce-979f-d0d4ac0f5a1b
-- title:
--   Geo Fin: finite ell bounded
-- statement:
--   The Geo Fin construction uses the finite ell bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticPolynomialsBoundedFinite.lean#L73-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticPolynomialsBoundedFinite.lean#L73-L105

import Mathlib
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
import Definitions.hex_59.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicCoeffNatDegreeSubEqMulCmConjStatement
import Definitions.hex_96.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonDenominatorOfValuationLeCofiniteStatement
import Definitions.hex_28.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticPolynomialsBoundedFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory.BCT
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.GeoFin
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.BCT.GeoFin.finite_ell_bounded : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (S : Set (Pl E)), IsSection S →
    ∀ γ : Pl E → WithZero (Multiplicative ℤ), (∀ w, γ w ≠ 0) → (∀ᶠ w in cofinite, γ w = 1) →
    {P : E[X] | P ∈ Ell E n ∧ ∀ w ∈ S, (∀ i, Valued.v ((atPl w P).coeff i) ≤ γ w) ∧
      (γ w)⁻¹ ≤ Valued.v ((atPl w P).coeff 0)}.Finite := by sorry
