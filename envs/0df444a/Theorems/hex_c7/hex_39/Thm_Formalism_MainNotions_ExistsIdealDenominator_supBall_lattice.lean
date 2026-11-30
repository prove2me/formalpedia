-- Prove2me | Theorems.hex_c7.hex_39.Thm_Formalism_MainNotions_ExistsIdealDenominator_supBall_lattice
-- name    : Formalism.MainNotions.ExistsIdealDenominator.supBall_lattice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T14:03:44.484691+00:00
-- url     : https://prove2.me/theorems/c7390846-1c15-4100-9b96-ada595d25c11
-- title:
--   Exists Ideal Denominator: sup Ball lattice
-- statement:
--   The Exists Ideal Denominator construction uses the sup Ball lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GaloisEquivariantKeyFunction.lean#L270-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GaloisEquivariantKeyFunction.lean#L270-L350

import Mathlib
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_2c.hex_3b.Def_Formalism_PadicSubsetSums_CentralIdempotents_CentralIdempotentIntegral
import Definitions.hex_e7.hex_d1.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWBoundedSeriesIntegral
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_a2.hex_38.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWUnitBallLattice
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.ExistsIdealDenominator
open Formalism.IrreducibleCountingLemmas.TW
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.MainNotions.ExistsIdealDenominator.supBall_lattice {K L V Pt : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedField L] [IsUltrametricDist L] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (φ : K →+* L) (hφ : ∀ a, ‖φ a‖ = ‖a‖) (ev : V →+ (Pt → L))
    (hsm : ∀ (a : K) (f : V) (y : Pt), ev (a • f) y = φ a * ev f y) (hinj : Function.Injective ev)
    (ϖ : K) (hϖ : ‖ϖ‖ < 1) (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖ϖ‖ ^ n) :
    ∃ (n : ℕ) (w : Fin n → V), ∀ f : V, (∀ y, ‖ev f y‖ ≤ 1) ↔
      ∃ c : Fin n → K, (∀ t, ‖c t‖ ≤ 1) ∧ f = ∑ t, c t • w t := by sorry
