-- Prove2me | Theorems.hex_7e.hex_6d.Thm_Formalism_MainNotions_LatticeVariant_sIdx_of_smul
-- name    : Formalism.MainNotions.LatticeVariant.sIdx_of_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:13:25.877873+00:00
-- url     : https://prove2.me/theorems/7e6d0636-d670-5cd4-8c71-82abd80529b2
-- title:
--   Lattice Variant: s Idx of smul
-- statement:
--   The Lattice Variant construction uses the s Idx of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L952-L973
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L952-L973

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
open scoped TensorProduct
open Formalism.IrreducibleCountingLemmas.TW (relLen)
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
variable {R W : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup W] [Module R W]
variable {d : ℕ} {e : Fin d → W}

theorem Formalism.MainNotions.LatticeVariant.sIdx_of_smul (l : ℕ) {V B0 : Submodule R W} {y z : Fin d → W} {c' : R} (hc : c' ≠ 0)
    (hyz : ∀ a, c' • y a = z a) (hz : LinearIndependent R z)
    (hzV : IsLatIn (Submodule.span R (Set.range z)) V) (hy : ∀ a, y a ∈ V) (hB : IsLatIn B0 V) :
    Formalism.MainNotions.IntegralHeckeForms.sIdx l B0 (Submodule.span R (Set.range y)) =
      Formalism.MainNotions.IntegralHeckeForms.sIdx l B0 (Submodule.span R (Set.range z)) - d * nval R l c' := by sorry
