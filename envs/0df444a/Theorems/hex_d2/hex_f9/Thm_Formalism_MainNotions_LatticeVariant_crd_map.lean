-- Prove2me | Theorems.hex_d2.hex_f9.Thm_Formalism_MainNotions_LatticeVariant_crd_map
-- name    : Formalism.MainNotions.LatticeVariant.crd_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:04:43.218335+00:00
-- url     : https://prove2.me/theorems/d2f93743-49b2-56a9-9a70-574495127ef8
-- title:
--   Lattice Variant: crd map
-- statement:
--   The Lattice Variant construction uses the crd map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L720-L751
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L720-L751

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
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open scoped TensorProduct
variable {O Fm : Type} [CommRing O] [AddCommGroup Fm] [Module O Fm]
variable {B : Submodule O Fm} {d : ℕ} (β : Module.Basis (Fin d) O B)
  (Λ : Type) [CommRing Λ] [Algebra O Λ]
variable {Λ}

theorem Formalism.MainNotions.LatticeVariant.crd_map [Module.Flat O Λ] (T : Module.End O Fm) (hT : B.map T ≤ B) (lam : Λ) {w : Fm ⊗[O] Λ}
    (h : IntIn B Λ w) :
    IntIn B Λ (TensorProduct.map T (LinearMap.mulLeft O lam) w) ∧
      crd β Λ (TensorProduct.map T (LinearMap.mulLeft O lam) w) =
        (lam • (matB β T hT).map (algebraMap O Λ)).mulVec (crd β Λ w) := by sorry
