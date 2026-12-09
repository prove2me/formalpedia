-- Prove2me | Theorems.hex_c5.hex_c4.Thm_GlobalTheory_KilledFinCentre_centre_orbit_finite
-- name    : GlobalTheory.KilledFinCentre.centre_orbit_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T00:31:55.493946+00:00
-- url     : https://prove2.me/theorems/c5c4cc04-f510-58e4-acb8-738df1eece50
-- title:
--   Killed Fin Centre: centre orbit finite
-- statement:
--   The Killed Fin Centre construction uses the centre orbit finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliKilledSmoothFunctionCentreOrbitFiniteDime.lean#L12-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliKilledSmoothFunctionCentreOrbitFiniteDime.lean#L12-L38

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_0d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCentreAnnihilatorCompatibleMaps
import Definitions.hex_78.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZalgEqAdjoinFiniteCapelliStatement
import Definitions.hex_23.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanAlgebraOrbitOfAnnihilatedStatement
import Definitions.hex_87.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigencharactersFiniteOfCommutingAnnihilatedStatement
import Definitions.hex_16.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliKilledSmoothFunctionCentreOrbitFiniteDime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.KilledFinCentre

theorem GlobalTheory.KilledFinCentre.centre_orbit_finite : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (b : ℕ) (q : (E →+* ℂ) → ℂ → Polynomial ℂ), (∀ τ u, q τ u ≠ 0) → ∃ (X' : Set (Module.End ℂ (Sm E b) → ℂ)) (D : ℕ), X'.Finite ∧ ∀ ψ : Sm E b, (∀ τ u, Polynomial.aeval (cap τ u) (q τ u) ψ = 0) → FiniteDimensional ℂ (Submodule.span ℂ ((fun z : Module.End ℂ (Sm E b) => z ψ) '' Zalg E b)) ∧ Module.finrank ℂ (Submodule.span ℂ ((fun z : Module.End ℂ (Sm E b) => z ψ) '' Zalg E b)) ≤ D ∧ ∀ (χ' : Module.End ℂ (Sm E b) → ℂ) (u : Sm E b), u ∈ Submodule.span ℂ ((fun z : Module.End ℂ (Sm E b) => z ψ) '' Zalg E b) → u ≠ 0 → (∀ z ∈ Zalg E b, z u = χ' z • u) → ∃ χ ∈ X', ∀ z ∈ Zalg E b, χ' z = χ z := by sorry
