-- Prove2me | Theorems.hex_a2.hex_46.Thm_UpperTheory_Kd_C7_pDivAlg
-- name    : UpperTheory.Kd.C7.pDivAlg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T16:30:06.08856+00:00
-- url     : https://prove2.me/theorems/a2469102-931d-53c2-a383-89fae66bf280
-- title:
--   C7: p Div Alg
-- statement:
--   The C7 construction uses the p Div Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/DivAlg.lean#L251-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/DivAlg.lean#L251-L325

import Definitions.hex_e5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
import Definitions.hex_ef.hex_12.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_DvdOfNormLe
import Definitions.hex_0c.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_DivAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col UpperTheory.Kd.C7
open UpperTheory.Kd.C7.DivAlg

theorem UpperTheory.Kd.C7.pDivAlg :
    UpperTheory.Kd.C7.SDivAlg := by sorry
