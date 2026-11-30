-- Prove2me | Theorems.hex_d8.hex_3d.Thm_Formalism_MainNotions_LatticeVariant_exists_mul_integral
-- name    : Formalism.MainNotions.LatticeVariant.exists_mul_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:37:39.018068+00:00
-- url     : https://prove2.me/theorems/d83d85df-58e0-54c1-a08f-b409c435ee81
-- title:
--   Lattice Variant: exists mul integral
-- statement:
--   The Lattice Variant construction uses the exists mul integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L2367-L2427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L2367-L2427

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
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω] (A : ValuationSubring Ω)

theorem Formalism.MainNotions.LatticeVariant.exists_mul_integral {x : Ω} (hx : A.valuation x ≤ 1) :
    ∀ (n : ℕ) (g : (integralClosure R Ω)[X]), g.natDegree ≤ n → aeval x g = 0 →
      (∃ j, ¬ A.valuation ((g.coeff j : integralClosure R Ω) : Ω) < 1) →
      ∃ s : integralClosure R Ω, ¬ A.valuation (s : Ω) < 1 ∧ IsIntegral R ((s : Ω) * x) := by sorry
