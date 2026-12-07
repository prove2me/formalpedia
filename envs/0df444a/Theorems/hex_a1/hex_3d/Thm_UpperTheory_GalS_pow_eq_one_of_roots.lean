-- Prove2me | Theorems.hex_a1.hex_3d.Thm_UpperTheory_GalS_pow_eq_one_of_roots
-- name    : UpperTheory.GalS.pow_eq_one_of_roots
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:19:52.085379+00:00
-- url     : https://prove2.me/theorems/a13dc78a-8bf0-5291-90c7-764714385fe4
-- title:
--   Gal S: pow eq one of roots
-- statement:
--   The Gal S construction uses the pow eq one of roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/PowEqOneOfRoots.lean#L36-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/PowEqOneOfRoots.lean#L36-L49

import Definitions.hex_19.hex_26.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_WeightsConjAlt
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_e0.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfIsPlaceOver
import Definitions.hex_95.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_PowEqOneOfRoots
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne
open scoped commutatorElement
open UpperTheory UpperTheory.GalS
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem UpperTheory.GalS.pow_eq_one_of_roots {n : ℕ} {f : End ℂ (Fin n → ℂ)} (hf : f.IsSemisimple) {m : ℕ}
    (k : ∀ z : ℂ, f.charpoly.IsRoot z → z ^ m = 1) : f ^ m = 1 := by sorry
