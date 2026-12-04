-- Prove2me | Theorems.hex_93.hex_83.Thm_GlobalTheory_PsCo_Pc3_stExpLow
-- name    : GlobalTheory.PsCo.Pc3.stExpLow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:41:31.50048+00:00
-- url     : https://prove2.me/theorems/938346af-2dca-5967-b399-d18cd5f78c1a
-- title:
--   Pc3: st Exp Low
-- statement:
--   The Pc3 construction uses the st Exp Low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjDiagReNonneg.lean#L191-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjDiagReNonneg.lean#L191-L209

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_67.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjDiagReNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PsCo.Pc1
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3
variable {n : ℕ}

theorem GlobalTheory.PsCo.Pc3.stExpLow : StExpLow := by sorry
