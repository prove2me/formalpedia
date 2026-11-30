-- Prove2me | Theorems.hex_b2.hex_c0.Thm_GlobalTheory_LieONB_coeff
-- name    : GlobalTheory.LieONB.coeff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:31:24.372769+00:00
-- url     : https://prove2.me/theorems/b2c0fbe3-7bb3-5154-8bf6-cb2ba1922358
-- title:
--   Lie ONB: coeff
-- statement:
--   The Lie ONB construction uses the coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasis.lean#L186-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasis.lean#L186-L191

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

theorem GlobalTheory.LieONB.coeff (ε : Fin n → Bool) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) (a b : Fin n) :
    ((X * (bas ε a b)ᴴ).trace).re = (X a b).re + (X a b).im := by sorry
