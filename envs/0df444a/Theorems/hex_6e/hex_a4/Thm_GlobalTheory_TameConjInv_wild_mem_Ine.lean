-- Prove2me | Theorems.hex_6e.hex_a4.Thm_GlobalTheory_TameConjInv_wild_mem_Ine
-- name    : GlobalTheory.TameConjInv.wild_mem_Ine
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:19:28.43558+00:00
-- url     : https://prove2.me/theorems/6ea4e87e-c2b7-5933-86df-4585b7fd4b1d
-- title:
--   Tame Conj Inv: wild mem Ine
-- statement:
--   The Tame Conj Inv construction uses the wild mem Ine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaTorsionQuotientConjInvariantDecomposition.lean#L15-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaTorsionQuotientConjInvariantDecomposition.lean#L15-L35

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
import Definitions.hex_1d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTorsionQuotientConjInvariantDecomposition
import Theorems.hex_17.hex_50.Thm_GlobalTheory_TameGenPowers_wild_mem_Ine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open Pointwise
open GlobalTheory GlobalTheory.TameConjInv
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.TameConjInv.wild_mem_Ine (B : ValuationSubring Ω) {σ : G ℚ Ω}
    (hσ : ∀ y : Ω, y ≠ 0 → B.valuation (σ y / y - 1) < 1) : σ ∈ Ine (F := ℚ) B := by sorry
