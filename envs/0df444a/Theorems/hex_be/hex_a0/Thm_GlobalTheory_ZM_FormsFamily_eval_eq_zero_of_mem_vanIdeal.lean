-- Prove2me | Theorems.hex_be.hex_a0.Thm_GlobalTheory_ZM_FormsFamily_eval_eq_zero_of_mem_vanIdeal
-- name    : GlobalTheory.ZM.FormsFamily.eval_eq_zero_of_mem_vanIdeal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:11:02.539732+00:00
-- url     : https://prove2.me/theorems/bea0d97b-0c39-4e23-a7dd-9807fe0c2b13
-- title:
--   Forms Family: eval eq zero of mem van Ideal
-- statement:
--   The Forms Family construction uses the eval eq zero of mem van Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L124-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L124-L127

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]

theorem GlobalTheory.ZM.FormsFamily.eval_eq_zero_of_mem_vanIdeal {d : ℕ} {p : Hh → σ → R} {F : MvPolynomial σ R} (hF : F ∈ vanIdeal d p)
    (h : Hh) : eval (p h) F = 0 := by sorry
