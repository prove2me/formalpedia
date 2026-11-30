-- Prove2me | Theorems.hex_7a.hex_7a.Thm_UpperTheory_InertGen_art_eq_one_of_q
-- name    : UpperTheory.InertGen.art_eq_one_of_q
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:09:45.091279+00:00
-- url     : https://prove2.me/theorems/7a7ab507-04cb-514b-9d51-8f736a80168c
-- title:
--   Inert Gen: art eq one of q
-- statement:
--   The Inert Gen construction uses the art eq one of q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/InertGen.lean#L130-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/InertGen.lean#L130-L165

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

theorem UpperTheory.InertGen.art_eq_one_of_q (u : (ZMod H.condN)ˣ) (hu : (u : ZMod H.condN).val ≡ 1 [MOD H.QS * H.d])
    (h : (H.art u).1.1 = 1) : H.art u = 1 := by sorry
