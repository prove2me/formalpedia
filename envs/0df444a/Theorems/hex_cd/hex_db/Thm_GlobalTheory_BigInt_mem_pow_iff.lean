-- Prove2me | Theorems.hex_cd.hex_db.Thm_GlobalTheory_BigInt_mem_pow_iff
-- name    : GlobalTheory.BigInt.mem_pow_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:59:36.317931+00:00
-- url     : https://prove2.me/theorems/cddba63b-790d-5c5b-b959-eec191eb17cf
-- title:
--   Big Int: mem pow iff
-- statement:
--   The Big Int construction uses the mem pow iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntegersCompletion.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntegersCompletion.lean#L86-L89

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_6c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPowSubPowLe
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegersCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open GlobalTheory GlobalTheory.BigInt
variable {C : Type} [NormedField C] [IsUltrametricDist C]
variable {F : Subfield C}
variable {π : ints F} (h0 : (π : C) ≠ 0) (h1 : ‖(π : C)‖ < 1)
  (hπ : ∀ y ∈ F, ‖y‖ < 1 → ‖y‖ ≤ ‖(π : C)‖)
include h0 h1 hπ

theorem GlobalTheory.BigInt.mem_pow_iff [IsDiscreteValuationRing (ints F)] (n : ℕ) (x : ints F) :
    x ∈ IsLocalRing.maximalIdeal (ints F) ^ n ↔ ‖(x : C)‖ ≤ ‖(π : C)‖ ^ n := by sorry
