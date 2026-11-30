-- Prove2me | Theorems.hex_d1.hex_fd.Thm_UpperTheory_V_Alg_M_mem_oz
-- name    : UpperTheory.V.Alg.M.mem_oz
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:25:04.9649+00:00
-- url     : https://prove2.me/theorems/d1fd193a-834c-5791-ad8e-20741571b544
-- title:
--   M: mem oz
-- statement:
--   The M construction uses the mem oz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/ToDegInjective.lean#L177-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/ToDegInjective.lean#L177-L177

import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_bd.hex_2d.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_UZGen
import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Formalism.MainNotions.V.Pf.V2.Calc
open UpperTheory UpperTheory.V UpperTheory.V.Alg UpperTheory.V.Alg.M
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜]

theorem UpperTheory.V.Alg.M.mem_oz {j : ℤ} {f : A} : f ∈ oz 𝒜 j ↔ f ∈ 𝒜 j := by sorry
