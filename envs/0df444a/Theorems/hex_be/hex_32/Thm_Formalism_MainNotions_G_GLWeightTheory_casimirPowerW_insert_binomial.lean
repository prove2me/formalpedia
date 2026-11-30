-- Prove2me | Theorems.hex_be.hex_32.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerW_insert_binomial
-- name    : Formalism.MainNotions.G.GLWeightTheory.casimirPowerW_insert_binomial
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:34:24.837005+00:00
-- url     : https://prove2.me/theorems/be326b4e-198c-55f6-9a8c-44bbea84c192
-- title:
--   GLWeight Theory: casimir Power W insert binomial
-- statement:
--   The GLWeight Theory construction uses the casimir Power W insert binomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CasimirPowerScaledInsertDividedPower.lean#L47-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CasimirPowerScaledInsertDividedPower.lean#L47-L58

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5f.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirPowerScaledInsertDividedPower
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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.casimirPowerW_insert_binomial {E : GLOps n K V} (hE : IsGLRep E) (c i : Fin n) (s : Finset (Fin n)) (his : i ∉ s)
    (hi : i ≠ c) (hs : ∀ j ∈ s, j ≠ c) (q : ℕ) :
    casimirPower E c (insert i s) q =
      ∑ k ∈ range (q + 1), (q.choose k) • ((E c i) ^ k * (casimirPower E c s (q - k) * (E i c) ^ k)) := by sorry
