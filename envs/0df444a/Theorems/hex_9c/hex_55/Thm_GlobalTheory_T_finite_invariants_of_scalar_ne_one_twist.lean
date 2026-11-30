-- Prove2me | Theorems.hex_9c.hex_55.Thm_GlobalTheory_T_finite_invariants_of_scalar_ne_one_twist
-- name    : GlobalTheory.T.finite_invariants_of_scalar_ne_one_twist
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:40:08.160557+00:00
-- url     : https://prove2.me/theorems/9c55df32-e4d3-56ce-974d-e2955a15b20e
-- title:
--   T: finite invariants of scalar ne one twist
-- statement:
--   The T construction uses the finite invariants of scalar ne one twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteInvariantsOfScalarNeOneTwistStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteInvariantsOfScalarNeOneTwistStatement.lean#L10-L13

import Mathlib
import Definitions.hex_83.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteInvariantsOfScalarNeOneTwist
import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_6c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteInvariantsOfScalarNeOneTwistStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_invariants_of_scalar_ne_one_twist : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)]
    {M : Type} [AddCommGroup M] [Module O M], (M ≃ₗ[O] Formalism.NG.KO O) → ∀ {G : Type} [Group G]
    (ρ : Representation O G M) (g : G) (a : O), a ≠ 1 → (∀ m, ρ g m = a • m) → Finite ρ.invariants := by sorry
