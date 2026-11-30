-- Prove2me | Theorems.hex_85.hex_33.Thm_Formalism_MainNotions_LatticeVariant_det_isUnit_of_eigen
-- name    : Formalism.MainNotions.LatticeVariant.det_isUnit_of_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:21:56.677257+00:00
-- url     : https://prove2.me/theorems/8533f9f8-56db-5e1d-9940-85ae7e92a719
-- title:
--   Lattice Variant: det is Unit of eigen
-- statement:
--   The Lattice Variant construction uses the det is Unit of eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L1282-L1371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L1282-L1371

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
open Polynomial
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAlgClosed (IsLocalRing.ResidueField O)]

theorem Formalism.MainNotions.LatticeVariant.det_isUnit_of_eigen {d : ℕ} {ι : Type} (Tm : ι → Matrix (Fin d) (Fin d) O)
    (hc : ∀ a b, Commute (Tm a) (Tm b)) (s : Finset ι) (c : ι → O)
    (h : ∀ x : Fin d → O, (∃ t, x t ∉ IsLocalRing.maximalIdeal O) → ∀ ev : ι → O,
      (∀ a t, ((Tm a).mulVec x - ev a • x) t ∈ IsLocalRing.maximalIdeal O) →
      IsUnit (1 + ∑ a ∈ s, c a * ev a)) :
    IsUnit (1 + ∑ a ∈ s, c a • Tm a).det := by sorry
