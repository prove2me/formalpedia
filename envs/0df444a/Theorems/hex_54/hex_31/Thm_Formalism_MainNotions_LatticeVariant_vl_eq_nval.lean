-- Prove2me | Theorems.hex_54.hex_31.Thm_Formalism_MainNotions_LatticeVariant_vl_eq_nval
-- name    : Formalism.MainNotions.LatticeVariant.vl_eq_nval
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:45:06.075663+00:00
-- url     : https://prove2.me/theorems/5431647e-2d7f-56d5-8bd3-2df6a0c5ca8b
-- title:
--   Lattice Variant: vl eq nval
-- statement:
--   The Lattice Variant construction uses the vl eq nval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L75-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L75-L124

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open Formalism.CyclotomicNorms (vl)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)

theorem Formalism.MainNotions.LatticeVariant.vl_eq_nval {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [NormedField L]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (φ : R →+* L) (hφ : ∀ a, ‖φ a‖ ≤ 1) (hl : ‖(ℓ : L)‖ = (ℓ : ℝ)⁻¹) :
    0 < (IsDiscreteValuationRing.addVal R (ℓ : R)).toNat ∧
    ∀ x : R, x ≠ 0 → φ x ≠ 0 ∧ vl ℓ (φ x) = nval R ℓ x := by sorry
