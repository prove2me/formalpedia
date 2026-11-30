-- Prove2me | Theorems.hex_a1.hex_5e.Thm_UpperTheory_V_LDataCardLeFinrank_ptCase_of_isTotallyComplex
-- name    : UpperTheory.V.LDataCardLeFinrank.ptCase_of_isTotallyComplex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:18:35.850387+00:00
-- url     : https://prove2.me/theorems/a15e7b36-4c31-53ba-a0f6-5c5f659fd740
-- title:
--   LData Card Le Finrank: pt Case of is Totally Complex
-- statement:
--   The LData Card Le Finrank construction uses the pt Case of is Totally Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/GaloisCohomologyLength/Formula.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/GaloisCohomologyLength/Formula.lean#L26-L27

import Mathlib
import Definitions.hex_14.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_NonemptyH0GlobalEquivGaloisImage
import Definitions.hex_91.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_VFormula
import Definitions.hex_50.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_Formula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.LDataCardLeFinrank
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime]

theorem UpperTheory.V.LDataCardLeFinrank.ptCase_of_isTotallyComplex (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] (l : ℕ) : PTCase F l := by sorry
