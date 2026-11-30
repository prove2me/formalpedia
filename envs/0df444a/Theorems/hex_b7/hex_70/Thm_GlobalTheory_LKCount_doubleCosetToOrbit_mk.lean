-- Prove2me | Theorems.hex_b7.hex_70.Thm_GlobalTheory_LKCount_doubleCosetToOrbit_mk
-- name    : GlobalTheory.LKCount.doubleCosetToOrbit_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:07:53.474954+00:00
-- url     : https://prove2.me/theorems/b770b7bf-d18b-5857-99a6-2a97939be396
-- title:
--   LKCount: double Coset To Orbit mk
-- statement:
--   The LKCount construction uses the double Coset To Orbit mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumDoubleCosetEqFinsumOrbit.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumDoubleCosetEqFinsumOrbit.lean#L21-L23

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

theorem GlobalTheory.LKCount.doubleCosetToOrbit_mk (ι : Γ →* G) (H : Subgroup Γ) (K : Subgroup G) (x : G) :
    doubleCosetToOrbit ι H K (DoubleCoset.mk _ _ x) =
      Quotient.mk (MulAction.orbitRel H (LeftCosets ι K)) (LeftCosets.mk ι K x) := by sorry
