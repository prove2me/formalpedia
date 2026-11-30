-- Prove2me | Theorems.hex_71.hex_26.Thm_GlobalTheory_PlaceOverPair_conj_sqrt
-- name    : GlobalTheory.PlaceOverPair.conj_sqrt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:15:37.115942+00:00
-- url     : https://prove2.me/theorems/71264e42-bac1-55a4-aa28-8697bb09580b
-- title:
--   Place Over Pair: conj sqrt
-- statement:
--   The Place Over Pair construction uses the conj sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnderSmulOfFix.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnderSmulOfFix.lean#L44-L50

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_d8.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderSmulOfFix
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host Formalism.FrobeniusOrbits
open scoped Pointwise
open GlobalTheory GlobalTheory.PlaceOverPair
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)

theorem GlobalTheory.PlaceOverPair.conj_sqrt : H.conj H.sqrtMinusD = -H.sqrtMinusD := by sorry
