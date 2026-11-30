-- Prove2me | Theorems.hex_b4.hex_a0.Thm_GlobalTheory_EX_BoxW_real_ne_zero
-- name    : GlobalTheory.EX.BoxW.real_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:30:16.146625+00:00
-- url     : https://prove2.me/theorems/b4a087f4-e3c4-5ce6-a877-f8502c50055e
-- title:
--   Box W: real ne zero
-- statement:
--   The Box W construction uses the real ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ThinScalesIffHostBound.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ThinScalesIffHostBound.lean#L95-L99

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_5b.hex_c9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_Analytic
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.GlobalTheoryTheory NumberField
variable {R : Ranks}

theorem GlobalTheory.EX.BoxW.real_ne_zero {s : Scale} {H : Host R} (h : BoxW s H) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : H.IsCharE χ) (hr : GlobalTheoryTheory.IsRealChar χ) (hN : H.q ∣ N ∨ H.d ∣ N) (β : ℝ) (hβ : 1 - 1 / 400 < β) :
    DirichletCharacter.LFunction χ β ≠ 0 := by sorry
