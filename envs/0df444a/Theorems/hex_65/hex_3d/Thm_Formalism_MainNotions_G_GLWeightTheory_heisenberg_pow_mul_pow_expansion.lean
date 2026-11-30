-- Prove2me | Theorems.hex_65.hex_3d.Thm_Formalism_MainNotions_G_GLWeightTheory_heisenberg_pow_mul_pow_expansion
-- name    : Formalism.MainNotions.G.GLWeightTheory.heisenberg_pow_mul_pow_expansion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:39:49.795818+00:00
-- url     : https://prove2.me/theorems/653d83b7-f408-5eba-be73-17780d591b49
-- title:
--   GLWeight Theory: heisenberg pow mul pow expansion
-- statement:
--   The GLWeight Theory construction uses the heisenberg pow mul pow expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HeisenbergDividedPowerExpansion.lean#L54-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HeisenbergDividedPowerExpansion.lean#L54-L89

import Definitions.hex_fb.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_RestAOfHighestVectorIntegrality
import Definitions.hex_8d.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HeisenbergDividedPowerExpansion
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
variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

theorem Formalism.MainNotions.G.GLWeightTheory.heisenberg_pow_mul_pow_expansion {X Y Z : A} (hZ : X * Y = Y * X + Z) (hZY : Z * Y = Y * Z) (hZX : X * Z = Z * X) (k l : ℕ) :
    X ^ k * Y ^ l = ∑ j ∈ range (k + 1),
      (((k.choose j * l.descFactorial j : ℕ) : K)) • (Y ^ (l - j) * Z ^ j * X ^ (k - j)) := by sorry
