-- Prove2me | Theorems.hex_90.hex_89.Thm_Formalism_MainNotions_N_CuspidalLatticeIdempotents_baseChange_preserves_unitary_of
-- name    : Formalism.MainNotions.N.CuspidalLatticeIdempotents.baseChange_preserves_unitary_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:00:52.69147+00:00
-- url     : https://prove2.me/theorems/9089da07-b587-5a20-8bf3-416d2de27beb
-- title:
--   Cuspidal Lattice Idempotents: base Change preserves unitary of
-- statement:
--   The Cuspidal Lattice Idempotents construction uses the base Change preserves unitary of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PrimesEffectiveChebotarev.lean#L199-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PrimesEffectiveChebotarev.lean#L199-L312

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_b2.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_ResidualIrreducibleOfTheoremThreePrime
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_01.hex_3f.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropositionOneCentralCount
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_19.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesOverLiterature_RayPrimeCountAllToSquarefree
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.CuspidalLatticeIdempotents
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open scoped ComplexOrder
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain

theorem Formalism.MainNotions.N.CuspidalLatticeIdempotents.baseChange_preserves_unitary_of (D : D7) (c₀ c₂ c₁ : ℝ) (h0 : 0 < c₀) (h1 : 2 ^ 14 / c₀ ≤ c₁) (h2 : c₂ ≤ c₁)
    (hM : ArithmeticCylinders.MrayRay D 1) (hP : ArithmeticCylinders.adm2 D c₀ c₂) : ArithmeticCylinders.Conclusion1 D c₁ := by sorry
