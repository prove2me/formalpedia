-- Prove2me | Theorems.hex_79.hex_16.Thm_GlobalTheory_IntTerm_lead_lo_mul
-- name    : GlobalTheory.IntTerm.lead_lo_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:15:32.087998+00:00
-- url     : https://prove2.me/theorems/7916a076-57dc-5a85-8e5d-b7e4292af07b
-- title:
--   Int Term: lead lo mul
-- statement:
--   The Int Term construction uses the lead lo mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MulVecMemLatMap.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MulVecMemLatMap.lean#L86-L90

import Mathlib
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IndepOfGqNeZero
import Definitions.hex_5c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMassConst
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable {m : ℕ} {u v : Matrix (Fin m) (Fin m) E}

theorem GlobalTheory.IntTerm.lead_lo_mul (Z : Matrix (Fin m) (Fin m) E) (hu : IsLo u) (l : ℕ) (hl : l ≤ m) :
    SgAlg.lead (u * Z) l hl = SgAlg.lead Z l hl := by sorry
