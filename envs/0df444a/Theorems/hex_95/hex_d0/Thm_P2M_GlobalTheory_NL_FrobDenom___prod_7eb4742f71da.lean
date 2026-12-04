-- Prove2me | Theorems.hex_95.hex_d0.Thm_P2M_GlobalTheory_NL_FrobDenom___prod_7eb4742f71da
-- name    : P2M_GlobalTheory_NL_FrobDenom___prod_7eb4742f71da
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:17:15.716559+00:00
-- url     : https://prove2.me/theorems/95d044d5-2f61-573c-aab2-7285b84d9643
-- title:
--   P2 M Global Theory NL Frob Denom   prod 7eb4742f71da: P2 M Global Theory NL Frob Denom   prod 7eb4742f71da
-- statement:
--   The P2 M Global Theory NL Frob Denom   prod 7eb4742f71da construction uses the P2 M Global Theory NL Frob Denom   prod 7eb4742f71da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfFrob.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfFrob.lean#L72-L77

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_b0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulLeft
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_d1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityTensorAinfCoefficients
import Definitions.hex_d9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeSandwichAinf
import Definitions.hex_2e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FrobDenom
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A]

theorem P2M_GlobalTheory_NL_FrobDenom___prod_7eb4742f71da (φ : A →ₐ[O] A) (X Q : A) (hXQ : φ X = X * Q) (m : ℕ) :
    φ (∏ j ∈ Finset.range (m + 1), (φ ^ j) X) =
      (∏ j ∈ Finset.range (m + 1), (φ ^ j) X) * ∏ j ∈ Finset.range (m + 1), (φ ^ j) Q := by sorry

alias «GlobalTheory».«NL».«FrobDenom».«φ_prod» := P2M_GlobalTheory_NL_FrobDenom___prod_7eb4742f71da
