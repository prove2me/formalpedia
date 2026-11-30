-- Prove2me | Theorems.hex_c6.hex_08.Thm_GlobalTheory_LieONB_bas_im
-- name    : GlobalTheory.LieONB.bas_im
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:51:02.497042+00:00
-- url     : https://prove2.me/theorems/c6081254-6e41-510b-8423-160f60b2163c
-- title:
--   Lie ONB: bas im
-- statement:
--   The Lie ONB construction uses the bas im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasis.lean#L64-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasis.lean#L64-L71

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

theorem GlobalTheory.LieONB.bas_im (ε : Fin n → Bool) (a b p q : Fin n) :
    (bas ε a b p q).im = (if a = p ∧ b = q then 1 / 2 else 0) +
      (if b = p ∧ a = q then (sg ε a * sg ε b) / 2 else 0) := by sorry
