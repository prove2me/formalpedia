-- Prove2me | Theorems.hex_65.hex_83.Thm_GlobalTheory_LKCount_map_conj_mul
-- name    : GlobalTheory.LKCount.map_conj_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:45:14.349989+00:00
-- url     : https://prove2.me/theorems/6583186f-d167-59e2-ba22-ffa6c8e8141b
-- title:
--   LKCount: map conj mul
-- statement:
--   The LKCount construction uses the map conj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerMassMapConj.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerMassMapConj.lean#L22-L27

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

theorem GlobalTheory.LKCount.map_conj_mul (B : Subgroup H) (x s : H) :
    (B.map (MulAut.conj s).toMonoidHom).map (MulAut.conj x).toMonoidHom =
      B.map (MulAut.conj (x * s)).toMonoidHom := by sorry
