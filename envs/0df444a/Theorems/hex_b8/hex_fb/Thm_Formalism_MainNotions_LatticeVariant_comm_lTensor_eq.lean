-- Prove2me | Theorems.hex_b8.hex_fb.Thm_Formalism_MainNotions_LatticeVariant_comm_lTensor_eq
-- name    : Formalism.MainNotions.LatticeVariant.comm_lTensor_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:21:22.916234+00:00
-- url     : https://prove2.me/theorems/b8fb567b-b532-44b7-8bae-02ccac5f60b7
-- title:
--   Lattice Variant: comm l Tensor eq
-- statement:
--   The Lattice Variant construction uses the comm l Tensor eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L785-L792
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L785-L792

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
import Theorems.hex_c5.hex_70.Thm_Formalism_CyclotomicNorms_PrismSpan_comm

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

theorem Formalism.MainNotions.LatticeVariant.comm_lTensor_eq [Module.Flat O Λ] {R' : Type} [CommRing R'] [Algebra O R'] (ev : Λ →ₐ[O] R')
    {w : Fm ⊗[O] Λ} (h : IntIn B Λ w) :
    (TensorProduct.comm O Fm R') (ev.toLinearMap.lTensor Fm w) =
      ∑ t, ev (crd β Λ w t) ⊗ₜ[O] (β t : Fm) := by sorry
