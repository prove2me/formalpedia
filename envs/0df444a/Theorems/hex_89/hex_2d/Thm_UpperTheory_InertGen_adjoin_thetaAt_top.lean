-- Prove2me | Theorems.hex_89.hex_2d.Thm_UpperTheory_InertGen_adjoin_thetaAt_top
-- name    : UpperTheory.InertGen.adjoin_thetaAt_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:58:04.224543+00:00
-- url     : https://prove2.me/theorems/892d5224-433a-5b05-aba2-44d88b5f1abc
-- title:
--   Inert Gen: adjoin theta At top
-- statement:
--   The Inert Gen construction uses the adjoin theta At top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/InertGen.lean#L185-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/InertGen.lean#L185-L226

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_e6.hex_f6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycBasic
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open UpperTheory UpperTheory.InertGen
open Formalism.HC Formalism.FrobeniusOrbits Formalism.BasicNotions
variable {R : Ranks} (H : Host R)

theorem UpperTheory.InertGen.adjoin_thetaAt_top {l : ℕ} (hl : l.Prime) (hS : ¬ l ∣ H.QS) :
    IntermediateField.adjoin ℚ ({thetaAt H.toHostRaw l, H.sqq, H.sqd} : Set H.E) = ⊤ := by sorry
