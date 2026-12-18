-- Prove2me | Theorems.hex_c7.hex_da.Thm_GlobalTheory_TameConjInv_eq_zero_of_wild
-- name    : GlobalTheory.TameConjInv.eq_zero_of_wild
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T09:51:32.529485+00:00
-- url     : https://prove2.me/theorems/c7daa04a-32b4-5279-9dea-077d1e791f79
-- title:
--   Tame Conj Inv: eq zero of wild
-- statement:
--   The Tame Conj Inv construction uses the eq zero of wild property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaTorsionQuotientConjInvariantDecomposition.lean#L53-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaTorsionQuotientConjInvariantDecomposition.lean#L53-L93

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
import Definitions.hex_1d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTorsionQuotientConjInvariantDecomposition
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_36.hex_6a.Thm_GlobalTheory_TameCharUnique_eq_zero_of_wild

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
variable [IsAlgClosure ℚ Ω]

theorem GlobalTheory.TameConjInv.eq_zero_of_wild (l : ℕ) [Fact l.Prime] (n : ℕ) (B : ValuationSubring Ω)
    (hlB : ¬ B.valuation (l : Ω) < 1) {P : Type} [AddCommGroup P] (F : G ℚ Ω → P)
    (htor : ∀ x : P, l ^ n • x = 0)
    (hlc : IsLocallyConstant (fun s : Ine (F := ℚ) B => F s))
    (hadd : ∀ s ∈ Ine (F := ℚ) B, ∀ t ∈ Ine (F := ℚ) B, F (s * t) = F s + F t)
    (σ : G ℚ Ω) (hσ : ∀ y : Ω, y ≠ 0 → B.valuation (σ y / y - 1) < 1) : F σ = 0 := by sorry
