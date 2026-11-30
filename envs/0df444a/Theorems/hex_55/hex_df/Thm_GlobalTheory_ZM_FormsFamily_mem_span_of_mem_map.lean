-- Prove2me | Theorems.hex_55.hex_df.Thm_GlobalTheory_ZM_FormsFamily_mem_span_of_mem_map
-- name    : GlobalTheory.ZM.FormsFamily.mem_span_of_mem_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:30:54.747307+00:00
-- url     : https://prove2.me/theorems/55df9a96-6cc7-571f-b0a1-eaf712861497
-- title:
--   Forms Family: mem span of mem map
-- statement:
--   The Forms Family construction uses the mem span of mem map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L40-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L40-L63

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

theorem GlobalTheory.ZM.FormsFamily.mem_span_of_mem_map {B : Type} [CommRing B] (φ : R →+* B) (I : Ideal (MvPolynomial σ R))
    {F : MvPolynomial σ B} (hF : F ∈ I.map (map φ)) : F ∈ Submodule.span B (map φ '' (I : Set (MvPolynomial σ R))) := by sorry
