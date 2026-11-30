-- Prove2me | Theorems.hex_96.hex_b7.Thm_GlobalTheory_LKCount_finsum_stabInv_conj
-- name    : GlobalTheory.LKCount.finsum_stabInv_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:45:09.64398+00:00
-- url     : https://prove2.me/theorems/96b75d9b-6a7a-587b-98c8-c48b007f4cda
-- title:
--   LKCount: finsum stab Inv conj
-- statement:
--   The LKCount construction uses the finsum stab Inv conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerMassMapConj.lean#L80-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerMassMapConj.lean#L80-L89

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerMassMapConj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.LKCount
variable {H : Type} [Group H]

theorem GlobalTheory.LKCount.finsum_stabInv_conj (A B : Subgroup H) (s : H) :
    (∑ᶠ q : DoubleCoset.Quotient (A : Set H) ((B.map (MulAut.conj s).toMonoidHom : Subgroup H) : Set H),
      stabInv A (B.map (MulAut.conj s).toMonoidHom) (Quotient.out q)) =
    ∑ᶠ q : DoubleCoset.Quotient (A : Set H) (B : Set H), stabInv A B (Quotient.out q) := by sorry
