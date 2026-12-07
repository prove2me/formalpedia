-- Prove2me | Theorems.hex_8d.hex_05.Thm_GlobalTheory_T_sum_twistedOrbitalIntegrals_eq_finsum_parametrised
-- name    : GlobalTheory.T.sum_twistedOrbitalIntegrals_eq_finsum_parametrised
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:10:02.311264+00:00
-- url     : https://prove2.me/theorems/8d05fc73-73d8-5406-b808-9c3792f2f4d9
-- title:
--   T: sum twisted Orbital Integrals eq finsum parametrised
-- statement:
--   The T construction uses the sum twisted Orbital Integrals eq finsum parametrised property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumTwistedOrbitalIntegralsEqFinsumParametrisedStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumTwistedOrbitalIntegralsEqFinsumParametrisedStatement.lean#L10-L11

import Mathlib
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTwistedOrbitalIntegralsEqFinsumParametrised
import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_93.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTwistedOrbitalIntegralsEqFinsumParametrisedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_twistedOrbitalIntegrals_eq_finsum_parametrised : ∀ (G : Type) [Group G] [TopologicalSpace G] (θ : G →* G) (Kg : Subgroup G) (S : Set G) (f : G → ℂ) (C : Type) (ι : C → G) (N : C → ℂ), (∀ c, ι c ∈ S) → (∀ y ∈ S, ∃ c g, y = g⁻¹ * ι c * θ g) → (∀ c c', (∃ g, ι c' = g⁻¹ * ι c * θ g) → c = c') → (∀ y g, g⁻¹ * y * θ g ∈ S ↔ y ∈ S) → (∀ y g, twOrb θ Kg (g⁻¹ * y * θ g) f = twOrb θ Kg y f) → (∀ c, twOrb θ Kg (ι c) f = N c) → clSum θ Kg S (fun _ => 1) f = ∑ᶠ c, N c := by sorry
