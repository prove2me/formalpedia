-- Prove2me | Theorems.hex_64.hex_bf.Thm_UpperTheory_frobenius_conj_of_galois_conjugate_places
-- name    : UpperTheory.frobenius_conj_of_galois_conjugate_places
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T15:52:30.321667+00:00
-- url     : https://prove2.me/theorems/64bf91da-3522-5047-994e-5c6aa2790459
-- title:
--   Upper Theory: frobenius conj of galois conjugate places
-- statement:
--   The Upper Theory construction uses the frobenius conj of galois conjugate places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FrobeniusConjOfGaloisConjugatePlaces.lean#L33-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FrobeniusConjOfGaloisConjugatePlaces.lean#L33-L53

import Definitions.hex_de.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SignAgreement_ExistsCompositumWithPrimeDegreeGalois
import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
import Definitions.hex_98.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FrobeniusConjOfGaloisConjugatePlaces
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Published UpperTheory.V.Af.Sol
open scoped Pointwise

theorem UpperTheory.frobenius_conj_of_galois_conjugate_places :
    UpperTheory.V.Af.Sol.FrobConj := by sorry
