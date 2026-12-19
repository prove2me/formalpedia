-- Prove2me | Theorems.hex_a5.hex_72.Thm_UpperTheory_Kd_C7_pToBasis
-- name    : UpperTheory.Kd.C7.pToBasis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T16:25:32.184453+00:00
-- url     : https://prove2.me/theorems/a5725099-8a36-53db-b350-a5106d15ceae
-- title:
--   C7: p To Basis
-- statement:
--   The C7 construction uses the p To Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/ToBasis.lean#L136-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/ToBasis.lean#L136-L190

import Definitions.hex_e5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
import Definitions.hex_b1.hex_43.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_KumAlg
import Definitions.hex_ef.hex_12.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_DvdOfNormLe
import Definitions.hex_44.hex_98.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FrobEx
import Definitions.hex_b1.hex_f5.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_ToBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col UpperTheory.Kd.C7
open UpperTheory.Kd.C7.ToBasisLogarithm

theorem UpperTheory.Kd.C7.pToBasis :
    UpperTheory.Kd.C7.SToBasis := by sorry
