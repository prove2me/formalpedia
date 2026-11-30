-- Prove2me | Theorems.hex_5f.hex_95.Thm_GlobalTheory_LieONB_trace_mul_single_conj
-- name    : GlobalTheory.LieONB.trace_mul_single_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:53:03.217188+00:00
-- url     : https://prove2.me/theorems/5f9519dc-66dc-5731-afab-ceb3a3091cc1
-- title:
--   Lie ONB: trace mul single conj
-- statement:
--   The Lie ONB construction uses the trace mul single conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasis.lean#L174-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasis.lean#L174-L176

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

theorem GlobalTheory.LieONB.trace_mul_single_conj (X : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) (c : ℂ) :
    (X * (Matrix.single a b c)ᴴ).trace = X a b * star c := by sorry
