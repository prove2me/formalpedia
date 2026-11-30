-- Prove2me | Theorems.hex_77.hex_5e.Thm_GlobalTheory_LKCount_MassChange_card_stab_dq
-- name    : GlobalTheory.LKCount.MassChange.card_stab_dq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:45:19.039634+00:00
-- url     : https://prove2.me/theorems/775ee838-e748-5a10-b4a7-0d6880386df5
-- title:
--   Mass Change: card stab dq
-- statement:
--   The Mass Change construction uses the card stab dq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MassMulVolumeCommensurable.lean#L170-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MassMulVolumeCommensurable.lean#L170-L177

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_1d.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerMassQuotient
import Definitions.hex_a6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreFiniteCard
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassMulVolumeCommensurable
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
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
open GlobalTheory GlobalTheory.LKCount GlobalTheory.LKCount.MassChange
open Formalism.L2.SG.Pf.StabilizerMassQuotient
variable {H : Type} [Group H]

theorem GlobalTheory.LKCount.MassChange.card_stab_dq (A C : Subgroup H) (q : DoubleCoset.Quotient (A : Set H) (C : Set H)) :
    Nat.card (MulAction.stabilizer A (dqEquiv A C q).out) =
      Nat.card (A ⊓ C.map (MulAut.conj (Quotient.out q)).toMonoidHom : Subgroup H) := by sorry
