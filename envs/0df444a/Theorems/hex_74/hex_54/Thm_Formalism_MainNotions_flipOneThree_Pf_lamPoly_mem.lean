-- Prove2me | Theorems.hex_74.hex_54.Thm_Formalism_MainNotions_flipOneThree_Pf_lamPoly_mem
-- name    : Formalism.MainNotions.flipOneThree.Pf.lamPoly_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:00:59.277881+00:00
-- url     : https://prove2.me/theorems/7454230f-0105-53df-b1df-d16826a9c246
-- title:
--   Pf: lam Poly mem
-- statement:
--   The Pf construction uses the lam Poly mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LamPolySmulRight.lean#L97-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LamPolySmulRight.lean#L97-L119

import Definitions.hex_25.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIsoDef
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_46.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorKP
import Definitions.hex_62.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FunctorComparisonOfSingleWeight
import Definitions.hex_0f.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {K : Type} [Field K] {S : Type} [Fintype S] {k n : ℕ}
variable (T : MvPolynomial (S × (Bool × (Fin k × Fin n))) K →ₗ[K] MvPolynomial (S × (Fin k × Fin n)) K)
variable (L : S → MvPolynomial (Bool × (Fin k × Fin n)) K →ₗ[K] MvPolynomial (Fin k × Fin n) K)
  (hT : ∀ Q : S → MvPolynomial (Bool × (Fin k × Fin n)) K,
    T (∏ s, rename (fun x => (s, x)) (Q s)) = ∏ s, blockEmb K s (L s (Q s)))
include hT

theorem Formalism.MainNotions.flipOneThree.Pf.lamPoly_mem {A : Type} [CommRing A] [Algebra A K] (Mv Mt Mr : S → Submodule A (MvPolynomial (Fin k × Fin n) K))
    (h : ∀ s, ∀ v ∈ Mv s, ∀ t ∈ Mt s, L s (blockEmb K true v * blockEmb K false t) ∈ Mr s) :
    ∀ V ∈ tensorLat A K Mv, ∀ W ∈ tensorLat A K Mt, lamPoly T V W ∈ tensorLat A K Mr := by sorry
