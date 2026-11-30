-- Prove2me | Theorems.hex_ab.hex_7b.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_len_le_gaussC
-- name    : Formalism.MainNotions.Gaps.SizeBoundsAlt.len_le_gaussC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:48.739302+00:00
-- url     : https://prove2.me/theorems/ab7bba2f-25b3-5882-81c8-cec3a552bb9b
-- title:
--   Size Bounds Alt: len le gauss C
-- statement:
--   The Size Bounds Alt construction uses the len le gauss C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1978-L2079
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1978-L2079

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
open Module
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {ι : Type}

theorem Formalism.MainNotions.Gaps.SizeBoundsAlt.len_le_gaussC {M : Submodule (𝓞 K) V} (hfgM : M.FG) {ρ : ℕ} {z : Fin ρ → (ι →₀ ℕ) →₀ V}
    (hz : ∀ k β, z k β ∈ M) (hW : ∃ φ : Fin ρ → V →ₗ[K] K, detPoly φ z ≠ 0) (la : HeightOneSpectrum (𝓞 K))
    {R F : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    (jF : MvPolynomial ι K →+* F)
    (hint : ∀ a : K, la.valuation K a ≤ 1 → jF (MvPolynomial.C a) ∈ Set.range (algebraMap R F))
    (hmon : ∀ β : ι →₀ ℕ, jF (MvPolynomial.monomial β 1) ∈ Set.range (algebraMap R F))
    (hgv : ∀ (p : MvPolynomial ι K) (β : ι →₀ ℕ) (r : R), p.coeff β ≠ 0 → algebraMap R F r = jF p →
      IsDiscreteValuationRing.addVal R r ≤ ((vAdd la (p.coeff β)).toNat : ℕ∞))
    {V1 : Type} [AddCommGroup V1] [Module F V1] [Module R V1] [IsScalarTower R F V1]
    (u : V →+ V1) (hu : ∀ (a : K) f, u (a • f) = jF (MvPolynomial.C a) • u f)
    (hext : ∀ φ : V →ₗ[K] K, ∃ φ1 : V1 →ₗ[F] F, ∀ f, φ1 (u f) = jF (MvPolynomial.C (φ f)))
    (Z : Submodule R V1)
    (hZ : Submodule.span R (Set.range fun k => ∑ β ∈ (z k).support, jF (MvPolynomial.monomial β 1) • u (z k β)) ≤ Z) :
    Module.length R (↥(Submodule.span R (u '' (M : Set V)) ⊓ (Submodule.span F (Set.range fun k =>
        ∑ β ∈ (z k).support, jF (MvPolynomial.monomial β 1) • u (z k β))).restrictScalars R) ⧸
      Z.comap (Submodule.span R (u '' (M : Set V)) ⊓ (Submodule.span F (Set.range fun k =>
        ∑ β ∈ (z k).support, jF (MvPolynomial.monomial β 1) • u (z k β))).restrictScalars R).subtype) ≤
      (gaussC M z la : ℕ∞) := by sorry
