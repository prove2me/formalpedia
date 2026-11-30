-- Prove2me | Theorems.hex_68.hex_75.Thm_GlobalTheory_HCF_one_mem_band
-- name    : GlobalTheory.HCF.one_mem_band
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:15:05.023055+00:00
-- url     : https://prove2.me/theorems/6875c9d6-f164-5ca6-a5db-8a025d0e83ef
-- title:
--   HCF: one mem band
-- statement:
--   The HCF construction uses the one mem band property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneMemBand.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneMemBand.lean#L30-L31

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_f7.hex_f1.Def_GroundTheory_AutomorphicForms_ReductionCore
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.HCF
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.HCF.one_mem_band : (1 : GA E a) ∈ band E a := by sorry
