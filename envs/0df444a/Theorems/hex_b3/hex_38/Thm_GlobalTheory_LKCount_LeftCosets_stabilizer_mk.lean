-- Prove2me | Theorems.hex_b3.hex_38.Thm_GlobalTheory_LKCount_LeftCosets_stabilizer_mk
-- name    : GlobalTheory.LKCount.LeftCosets.stabilizer_mk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:31.041344+00:00
-- url     : https://prove2.me/theorems/b33821e9-6596-5a51-ba7a-8529c9efeb57
-- title:
--   Left Cosets: stabilizer mk
-- statement:
--   The Left Cosets construction uses the stabilizer mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabEqStabilizer.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabEqStabilizer.lean#L42-L52

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_11.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabEqStabilizer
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
open GlobalTheory GlobalTheory.LKCount
open GlobalTheory.LKCount.LeftCosets
variable {Γ G : Type} [Group Γ] [Group G] (ι : Γ →* G) (K : Subgroup G)
variable {ι K}

theorem GlobalTheory.LKCount.LeftCosets.stabilizer_mk (x : G) :
    MulAction.stabilizer Γ (mk ι K x) = (K.map (MulAut.conj x).toMonoidHom).comap ι := by sorry
