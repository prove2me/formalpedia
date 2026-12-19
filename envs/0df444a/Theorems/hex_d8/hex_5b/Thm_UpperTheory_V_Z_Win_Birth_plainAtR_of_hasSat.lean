-- Prove2me | Theorems.hex_d8.hex_5b.Thm_UpperTheory_V_Z_Win_Birth_plainAtR_of_hasSat
-- name    : UpperTheory.V.Z.Win.Birth.plainAtR_of_hasSat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T04:01:50.692255+00:00
-- url     : https://prove2.me/theorems/d85b47b9-c4a2-5656-ad1d-ea8e42189308
-- title:
--   Birth: plain At R of has Sat
-- statement:
--   The Birth construction uses the plain At R of has Sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/PrimeIndexConstruction/SphPlain.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/PrimeIndexConstruction/SphPlain.lean#L114-L117

import Definitions.hex_3c.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PrimeIndexConstruction_GenericR
import Definitions.hex_82.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_LocCompR
import Definitions.hex_89.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_SatLocFree
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubquotientProdIrrUc
import Definitions.hex_05.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologicalLocalComponentExponents
import Definitions.hex_08.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FieldPointLiftsGenericFibre
import Definitions.hex_55.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnitaryDualGLOfTwo
import Definitions.hex_00.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PrimeIndexConstruction_SphPlain
import Theorems.hex_bc.hex_b8.Thm_GlobalTheory_CuspRep_CompUniq_isotypic
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CuspRep GlobalTheory.RoadU GlobalTheory.LocLanglands UpperTheory.V UpperTheory.V.Af UpperTheory.V.Z.Win
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Win UpperTheory.V.Z.Win.Birth
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.V.Z.Win.Birth.plainAtR_of_hasSat {n : ℕ} (hn : 1 ≤ n) (π : TR.CuspSub F n) (v : HeightOneSpectrum (𝓞 F)) (B : Multiset ℂˣ)
    (hB : π.HasSat v B) : PlainAtR π v := by sorry
