-- Prove2me | Theorems.hex_52.hex_51.Thm_GlobalTheory_LKCount_doubleCosetToOrbit_bijective
-- name    : GlobalTheory.LKCount.doubleCosetToOrbit_bijective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:07:41.674109+00:00
-- url     : https://prove2.me/theorems/5251042b-5604-598f-b778-26541a6ddef9
-- title:
--   LKCount: double Coset To Orbit bijective
-- statement:
--   The LKCount construction uses the double Coset To Orbit bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumDoubleCosetEqFinsumOrbit.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumDoubleCosetEqFinsumOrbit.lean#L25-L40

import Definitions.hex_11.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabEqStabilizer
import Definitions.hex_98.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetEqFinsumOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKCount
open GlobalTheory GlobalTheory.LKCount
variable {Γ G : Type} [Group Γ] [Group G]

theorem GlobalTheory.LKCount.doubleCosetToOrbit_bijective (ι : Γ →* G) (H : Subgroup Γ) (K : Subgroup G) :
    Function.Bijective (doubleCosetToOrbit ι H K) := by sorry
