-- Prove2me | Theorems.hex_64.hex_ea.Thm_GlobalTheory_PsCo_Pc3_exp_neg_pB
-- name    : GlobalTheory.PsCo.Pc3.exp_neg_pB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:11:52.849614+00:00
-- url     : https://prove2.me/theorems/64ea5763-3436-598b-bb10-4d75f99a1e33
-- title:
--   Pc3: exp neg p B
-- statement:
--   The Pc3 construction uses the exp neg p B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjDiagReNonneg.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjDiagReNonneg.lean#L79-L85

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

theorem GlobalTheory.PsCo.Pc3.exp_neg_pB (ε : Fin n → Bool) (B : Mode ε → ℂ) :
    NormedSpace.exp (-pB ε B) = sgM ε * NormedSpace.exp (pB ε B) * sgM ε := by sorry
