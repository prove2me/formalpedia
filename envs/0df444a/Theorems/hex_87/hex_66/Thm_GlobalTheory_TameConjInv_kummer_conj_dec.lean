-- Prove2me | Theorems.hex_87.hex_66.Thm_GlobalTheory_TameConjInv_kummer_conj_dec
-- name    : GlobalTheory.TameConjInv.kummer_conj_dec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T09:51:28.318525+00:00
-- url     : https://prove2.me/theorems/876669fd-ed92-5ad6-8a93-1382d2583e38
-- title:
--   Tame Conj Inv: kummer conj dec
-- statement:
--   The Tame Conj Inv construction uses the kummer conj dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaTorsionQuotientConjInvariantDecomposition.lean#L262-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaTorsionQuotientConjInvariantDecomposition.lean#L262-L274

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
import Definitions.hex_1d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTorsionQuotientConjInvariantDecomposition
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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

theorem GlobalTheory.TameConjInv.kummer_conj_dec {l : ℕ} [Fact l.Prime] {n : ℕ} {w : Pl} {B : ValuationSubring Ω}
    (hB : IsPlaceOver B w) (hl : ((l : ℕ) : 𝓞 ℚ) ∉ w.asIdeal) (a : ℚˣ) {g s : G ℚ Ω}
    (hg1 : PadicInt.toZModPow n ((cycZ ℚ Ω l g : ℤ_[l]ˣ) : ℤ_[l]) = 1) (hs : s ∈ Ine (F := ℚ) B) :
    PadicInt.toZModPow n (GlobalTheory.WeilDeligne.kummer l a (g * s * g⁻¹)) =
      PadicInt.toZModPow n (GlobalTheory.WeilDeligne.kummer l a s) := by sorry
