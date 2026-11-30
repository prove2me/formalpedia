-- Prove2me | Theorems.hex_57.hex_73.Thm_GlobalTheory_ZM_FormsFamily_cmp_tmul
-- name    : GlobalTheory.ZM.FormsFamily.cmp_tmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:10:42.415392+00:00
-- url     : https://prove2.me/theorems/57731342-ed09-438b-97c8-c26ef40d4778
-- title:
--   Forms Family: cmp tmul
-- statement:
--   The Forms Family construction uses the cmp tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L22-L24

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

theorem GlobalTheory.ZM.FormsFamily.cmp_tmul (B : Type) [CommRing B] [Algebra R B] (e : ℕ) (b : B) (F : homogeneousSubmodule σ R e) :
    cmp B e (b ⊗ₜ F) = b • map (algebraMap R B) (F : MvPolynomial σ R) := by sorry
