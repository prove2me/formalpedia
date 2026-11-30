-- Prove2me | Theorems.hex_c5.hex_88.Thm_Formalism_MainNotions_LatticeVariant_comm_lTensor_eq_vecOf
-- name    : Formalism.MainNotions.LatticeVariant.comm_lTensor_eq_vecOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:20:07.887048+00:00
-- url     : https://prove2.me/theorems/c588c8a7-1647-546b-b9bf-f06cea8c920c
-- title:
--   Lattice Variant: comm l Tensor eq vec Of
-- statement:
--   The Lattice Variant construction uses the comm l Tensor eq vec Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L1050-L1058
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L1050-L1058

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
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
variable {O Fm : Type} [CommRing O] [AddCommGroup Fm] [Module O Fm]
  {B : Submodule O Fm} {d : ℕ} (β : Module.Basis (Fin d) O B)
variable {Λ : Type} [CommRing Λ] [Algebra O Λ] [Module.Flat O Λ]

theorem Formalism.MainNotions.LatticeVariant.comm_lTensor_eq_vecOf {R' : Type} [CommRing R'] [Algebra O R'] (ev : Λ →ₐ[O] R')
    {w : Fin d → Fm ⊗[O] Λ} (h : ∀ a, IntIn B Λ (w a)) (a : Fin d) :
    (TensorProduct.comm O Fm R') (ev.toLinearMap.lTensor Fm (w a)) =
      vecOf (fun t => (1 : R') ⊗ₜ[O] (β t : Fm)) ((mxOf β Λ w).map ev) a := by sorry
