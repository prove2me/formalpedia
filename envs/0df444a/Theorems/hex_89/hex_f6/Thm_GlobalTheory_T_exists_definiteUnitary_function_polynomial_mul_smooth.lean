-- Prove2me | Theorems.hex_89.hex_f6.Thm_GlobalTheory_T_exists_definiteUnitary_function_polynomial_mul_smooth
-- name    : GlobalTheory.T.exists_definiteUnitary_function_polynomial_mul_smooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:43:52.735055+00:00
-- url     : https://prove2.me/theorems/89f60f3d-4975-521a-812c-9e2d826f894f
-- title:
--   T: exists definite Unitary function polynomial mul smooth
-- statement:
--   The T construction uses the exists definite Unitary function polynomial mul smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDefiniteUnitaryFunctionPolynomialMulSmoothStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDefiniteUnitaryFunctionPolynomialMulSmoothStatement.lean#L6-L7

import Mathlib
import Definitions.hex_14.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDefiniteUnitaryFunctionPolynomialMulSmooth
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_c4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDefiniteUnitaryFunctionPolynomialMulSmoothStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_definiteUnitary_function_polynomial_mul_smooth : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (m : ℕ) (p : Fin m → infU E n → ℂ) (e : Fin m → finU E n → ℂ), (∀ i, p i ∈ Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j}) → (∀ i, ∃ V : Subgroup (finU E n), IsOpen (V : Set (finU E n)) ∧ ∀ u ∈ V, ∀ g, e i (g * u) = e i g) → ∃ φ : UA E n → ℂ, Continuous φ ∧ IsOpen {k : finU E n | RU E n k φ = φ} ∧ FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : infU E n => RU E n k φ)) ∧ ∀ (g : finU E n) (k : infU E n), φ (g.1 * k.1) = ∑ i, p i k * e i g := by sorry
