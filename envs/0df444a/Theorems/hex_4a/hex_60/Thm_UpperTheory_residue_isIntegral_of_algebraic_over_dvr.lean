-- Prove2me | Theorems.hex_4a.hex_60.Thm_UpperTheory_residue_isIntegral_of_algebraic_over_dvr
-- name    : UpperTheory.residue_isIntegral_of_algebraic_over_dvr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:32:55.785269+00:00
-- url     : https://prove2.me/theorems/4a602e0c-1d76-5a6a-9aa9-34406c73e6c7
-- title:
--   Upper Theory: residue is Integral of algebraic over dvr
-- statement:
--   The Upper Theory construction uses the residue is Integral of algebraic over dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ResidueIsIntegralOfAlgebraicOverDvr.lean#L23-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ResidueIsIntegralOfAlgebraicOverDvr.lean#L23-L65

import Mathlib
import Definitions.hex_48.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ResidueIsIntegralOfAlgebraicOverDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open Polynomial

theorem UpperTheory.residue_isIntegral_of_algebraic_over_dvr :
    ∀ (A K : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)] [Field K] (V : ValuationSubring K) (f : A →+* V), Function.Injective f → IsLocalHom f → ∀ x : V, (∃ p : Polynomial A, p ≠ 0 ∧ p.eval₂ (V.subtype.comp f) x = 0) → IsIntegral ℤ (IsLocalRing.residue V x) := by sorry
