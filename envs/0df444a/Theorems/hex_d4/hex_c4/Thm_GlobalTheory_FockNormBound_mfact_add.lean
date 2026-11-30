-- Prove2me | Theorems.hex_d4.hex_c4.Thm_GlobalTheory_FockNormBound_mfact_add
-- name    : GlobalTheory.FockNormBound.mfact_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:28:57.452133+00:00
-- url     : https://prove2.me/theorems/d4c49f2b-f9d7-57f9-ae8c-05ee57cb91df
-- title:
--   Fock Norm Bound: mfact add
-- statement:
--   The Fock Norm Bound construction uses the mfact add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockNormBoundsMulXPderiv.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockNormBoundsMulXPderiv.lean#L23-L34

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_35.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockNormBoundsMulXPderiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockNormBound

theorem GlobalTheory.FockNormBound.mfact_add {σ : Type} [DecidableEq σ] (α : σ →₀ ℕ) (i : σ) :
    mfact (α + Finsupp.single i 1) = ((α i : ℝ) + 1) * mfact α := by sorry
