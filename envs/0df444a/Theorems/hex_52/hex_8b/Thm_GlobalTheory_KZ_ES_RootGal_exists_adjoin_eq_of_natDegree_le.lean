-- Prove2me | Theorems.hex_52.hex_8b.Thm_GlobalTheory_KZ_ES_RootGal_exists_adjoin_eq_of_natDegree_le
-- name    : GlobalTheory.KZ.ES.RootGal.exists_adjoin_eq_of_natDegree_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:45:18.534987+00:00
-- url     : https://prove2.me/theorems/528b0561-100a-48c9-9dfd-d10232e2a21d
-- title:
--   Root Gal: exists adjoin eq of nat Degree le
-- statement:
--   The Root Gal construction uses the exists adjoin eq of nat Degree le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootFFiniteGaloisIsPGroup.lean#L12-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootFFiniteGaloisIsPGroup.lean#L12-L49

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal

theorem GlobalTheory.KZ.ES.RootGal.exists_adjoin_eq_of_natDegree_le {F E : Type} [Field F] [Field E] [CharZero F] [Algebra F E]
    (L : IntermediateField F E) (B : ℕ) (key : ∀ y ∈ L, IsIntegral F y ∧ (minpoly F y).natDegree ≤ B) :
    ∃ x ∈ L, L ≤ F⟮x⟯ := by sorry
