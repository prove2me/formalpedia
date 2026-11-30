-- Prove2me | Theorems.hex_c7.hex_68.Thm_GlobalTheory_PsCo_Pc1_dZ_add_smul
-- name    : GlobalTheory.PsCo.Pc1.dZ_add_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:16:45.93358+00:00
-- url     : https://prove2.me/theorems/c76864a8-fbbc-5119-83cd-1951f97f6b33
-- title:
--   Pc1: d Z add smul
-- statement:
--   The Pc1 construction uses the d Z add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugationDerivCutoffPolynomialMemUnitarySpan.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugationDerivCutoffPolynomialMemUnitarySpan.lean#L37-L48

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_c5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugationDerivCutoffPolynomialMemUnitarySpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc1

theorem GlobalTheory.PsCo.Pc1.dZ_add_smul {n : ℕ} (ε : Fin n → Bool) (A B : Mat n) (c : ℂ) :
    dZ ε (A + c • B) = dZ ε A + c • dZ ε B := by sorry
