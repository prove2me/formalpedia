-- Prove2me | Theorems.hex_b0.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_HT_exists_smul_mem_of_mem_span_val
-- name    : GlobalTheory.CompanionTheory.Ar.HT.exists_smul_mem_of_mem_span_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:56:41.230839+00:00
-- url     : https://prove2.me/theorems/b02c635d-c1b5-41f7-8ef2-9ed573548aa1
-- title:
--   HT: exists smul mem of mem span val
-- statement:
--   The HT construction uses the exists smul mem of mem span val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsTotallyRealEvenNegPlacesLocalNorm.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsTotallyRealEvenNegPlacesLocalNorm.lean#L9-L37

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_b3.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FgInfRestrictScalarsOfIntegers
import Definitions.hex_7d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsTotallyRealEvenNegPlacesLocalNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField

theorem GlobalTheory.CompanionTheory.Ar.HT.exists_smul_mem_of_mem_span_val {C : Type} [Field C] {v : Valuation C NNReal} {O : Type}
    [CommRing O] [Algebra O C] (hv : v.Integers O) {V : Type} [AddCommGroup V] [Module C V]
    [Module O V] [IsScalarTower O C V] (L : Submodule O V) {u : V}
    (hu : u ∈ Submodule.span C (L : Set V)) : ∃ c : C, c ≠ 0 ∧ c • u ∈ L := by sorry
