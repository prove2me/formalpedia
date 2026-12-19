-- Prove2me | Theorems.hex_53.hex_61.Thm_UpperTheory_V_Th_core_of
-- name    : UpperTheory.V.Th.core_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T17:38:06.218399+00:00
-- url     : https://prove2.me/theorems/5361431c-a7b2-5079-a9d6-c386da62ba9c
-- title:
--   Th: core of
-- statement:
--   The Th construction uses the core of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/GaloisRepresentationTypes/CoreOf.lean#L24-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/GaloisRepresentationTypes/CoreOf.lean#L24-L77

import Definitions.hex_5a.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_OrdZero
import Definitions.hex_05.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_OrdVan2
import Definitions.hex_43.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_RegDet
import Definitions.hex_b4.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CharacteristicPolynomials_PolNorm
import Definitions.hex_1c.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CharacteristicPolynomials_RedBChiComap
import Definitions.hex_d1.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CharacteristicPolynomials_EpsDec
import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_RelKill
import Definitions.hex_a7.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LocCFTAll
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_0d.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_CoreOf
import Theorems.hex_4d.hex_c0.Thm_Formalism_IndefR_LatticeTransfer_core_of
import Theorems.hex_e0.hex_5b.Thm_Formalism_MainNotions_ChainTied_core_of
import Theorems.hex_ba.hex_62.Thm_PI_EntAtD_W_core_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial Matrix UpperTheory.V UpperTheory.V.HV UpperTheory.V.Alg GlobalTheory.GalOfCusp

theorem UpperTheory.V.Th.core_of :
    Th.OrdVan2 → W.PhiAll → Th.Core := by sorry
