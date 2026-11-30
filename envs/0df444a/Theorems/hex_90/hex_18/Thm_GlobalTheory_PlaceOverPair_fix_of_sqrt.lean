-- Prove2me | Theorems.hex_90.hex_18.Thm_GlobalTheory_PlaceOverPair_fix_of_sqrt
-- name    : GlobalTheory.PlaceOverPair.fix_of_sqrt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:15:40.016745+00:00
-- url     : https://prove2.me/theorems/90188d56-7246-5ca7-b543-e285439dd741
-- title:
--   Place Over Pair: fix of sqrt
-- statement:
--   The Place Over Pair construction uses the fix of sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnderSmulOfFix.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnderSmulOfFix.lean#L52-L62

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_d8.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderSmulOfFix
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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

theorem GlobalTheory.PlaceOverPair.fix_of_sqrt (σ : H.E ≃ₐ[ℚ] H.E) (h : σ H.sqrtMinusD = H.sqrtMinusD) (x : H.K) :
    σ (algebraMap H.K H.E x) = algebraMap H.K H.E x := by sorry
