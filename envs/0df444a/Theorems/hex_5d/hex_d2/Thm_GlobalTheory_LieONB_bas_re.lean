-- Prove2me | Theorems.hex_5d.hex_d2.Thm_GlobalTheory_LieONB_bas_re
-- name    : GlobalTheory.LieONB.bas_re
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:52:45.090042+00:00
-- url     : https://prove2.me/theorems/5dd2f05d-2384-53f5-97f4-acd045491cb0
-- title:
--   Lie ONB: bas re
-- statement:
--   The Lie ONB construction uses the bas re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasis.lean#L55-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasis.lean#L55-L62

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

theorem GlobalTheory.LieONB.bas_re (ε : Fin n → Bool) (a b p q : Fin n) :
    (bas ε a b p q).re = (if a = p ∧ b = q then 1 / 2 else 0) +
      (if b = p ∧ a = q then -(sg ε a * sg ε b) / 2 else 0) := by sorry
