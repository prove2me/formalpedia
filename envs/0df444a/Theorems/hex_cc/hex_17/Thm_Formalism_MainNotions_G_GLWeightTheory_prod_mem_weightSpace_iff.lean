-- Prove2me | Theorems.hex_cc.hex_17.Thm_Formalism_MainNotions_G_GLWeightTheory_prod_mem_weightSpace_iff
-- name    : Formalism.MainNotions.G.GLWeightTheory.prod_mem_weightSpace_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:20:15.670385+00:00
-- url     : https://prove2.me/theorems/cc17b5a1-032e-5785-87e4-92a6044486c1
-- title:
--   GLWeight Theory: prod mem weight Space iff
-- statement:
--   The GLWeight Theory construction uses the prod mem weight Space iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EquivariantInjectiveOfCyclic.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EquivariantInjectiveOfCyclic.lean#L19-L22

import Definitions.hex_25.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantKillsCyclicOfZero
import Definitions.hex_d8.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantInjectiveOfCyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

theorem Formalism.MainNotions.G.GLWeightTheory.prod_mem_weightSpace_iff (E : GLOps n K V) (E' : GLOps n K V') (mu : Fin n → ℤ) (z : V × V') :
    z ∈ weightSp (prodRepresentation E E') mu ↔ z.1 ∈ weightSp E mu ∧ z.2 ∈ weightSp E' mu := by sorry
