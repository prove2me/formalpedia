-- Prove2me | Theorems.hex_b8.hex_5b.Thm_UpperTheory_V_h1TwistConjByLift_eq_of_isLift_of_isLift
-- name    : UpperTheory.V.h1TwistConjByLift_eq_of_isLift_of_isLift
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:45:10.26354+00:00
-- url     : https://prove2.me/theorems/b85b2b70-f4dd-420c-a968-5e3780e8ad02
-- title:
--   V: h1 Twist Conj By Lift eq of is Lift of is Lift
-- statement:
--   The V construction uses the h1 Twist Conj By Lift eq of is Lift of is Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PartsConj.lean#L224-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PartsConj.lean#L224-L228

import Definitions.hex_b0.hex_d1.Def_Formalism_GaloisCohomology_Statement
import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open UpperTheory UpperTheory.V
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable {τ : F ≃+* F} {σ : Ω ≃+* Ω}
variable [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime]

theorem UpperTheory.V.h1TwistConjByLift_eq_of_isLift_of_isLift (D : LData F Ω l) (e : ℤ) {σ' : Ω ≃+* Ω} (h : IsLift τ σ) (h' : IsLift τ σ') :
    h1TwistConjByLift D e h = h1TwistConjByLift D e h' := by sorry
