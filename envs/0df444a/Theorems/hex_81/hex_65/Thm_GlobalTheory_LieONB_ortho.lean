-- Prove2me | Theorems.hex_81.hex_65.Thm_GlobalTheory_LieONB_ortho
-- name    : GlobalTheory.LieONB.ortho
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:41:37.785126+00:00
-- url     : https://prove2.me/theorems/8165e68a-5d0d-5437-9e5f-47a41d9609b2
-- title:
--   Lie ONB: ortho
-- statement:
--   The Lie ONB construction uses the ortho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasis.lean#L193-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasis.lean#L193-L214

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.LieONB
variable {n : ℕ}

theorem GlobalTheory.LieONB.ortho (ε : Fin n → Bool) (a b p q : Fin n) :
    ((bas ε a b * (bas ε p q)ᴴ).trace).re = if (a, b) = (p, q) then 1 else 0 := by sorry
