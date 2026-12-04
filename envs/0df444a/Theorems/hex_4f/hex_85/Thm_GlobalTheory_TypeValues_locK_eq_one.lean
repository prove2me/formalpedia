-- Prove2me | Theorems.hex_4f.hex_85.Thm_GlobalTheory_TypeValues_locK_eq_one
-- name    : GlobalTheory.TypeValues.locK_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:44:57.45365+00:00
-- url     : https://prove2.me/theorems/4f856dd5-c796-501c-98cd-ed59312805f5
-- title:
--   Type Values: loc K eq one
-- statement:
--   The Type Values construction uses the loc K eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntValuationEqOfMem.lean#L45-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntValuationEqOfMem.lean#L45-L61

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory GlobalTheory.TypeValues
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.TypeValues.locK_eq_one {χ : HChar L} {v : HeightOneSpectrum (𝓞 L)} (h : χ.TameAt v) (k : Lˣ) (a : 𝓞 L) (hk : (k : L) = a)
    (ha : a - 1 ∈ v.asIdeal) : χ.locK v k = 1 := by sorry
