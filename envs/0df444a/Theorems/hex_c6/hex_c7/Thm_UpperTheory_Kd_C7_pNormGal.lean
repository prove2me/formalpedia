-- Prove2me | Theorems.hex_c6.hex_c7.Thm_UpperTheory_Kd_C7_pNormGal
-- name    : UpperTheory.Kd.C7.pNormGal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T18:40:57.035787+00:00
-- url     : https://prove2.me/theorems/c6c778d1-0484-56ee-958c-0b2af56d8ed9
-- title:
--   C7: p Norm Gal
-- statement:
--   The C7 construction uses the p Norm Gal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/NormGal.lean#L227-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/NormGal.lean#L227-L273

import Definitions.hex_e5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
import Definitions.hex_52.hex_24.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PresTr
import Definitions.hex_b1.hex_43.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_KumAlg
import Definitions.hex_50.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_KumTriv
import Definitions.hex_ef.hex_12.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_DvdOfNormLe
import Definitions.hex_f2.hex_ff.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PolyEx
import Definitions.hex_b3.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_NormGal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col UpperTheory.Kd.C7

theorem UpperTheory.Kd.C7.pNormGal :
    UpperTheory.Kd.C7.SNormGal := by sorry
