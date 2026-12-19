-- Prove2me | Theorems.hex_b7.hex_7a.Thm_UpperTheory_V_Sd_holHk
-- name    : UpperTheory.V.Sd.holHk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T15:14:16.813343+00:00
-- url     : https://prove2.me/theorems/b77a600a-5f44-51be-bf08-95980a2cad79
-- title:
--   Sd: hol Hk
-- statement:
--   The Sd construction uses the hol Hk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/ExistsIdele.lean#L402-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/ExistsIdele.lean#L402-L459

import Definitions.hex_f3.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
import Definitions.hex_ed.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_UopSum
import Definitions.hex_ce.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_GlobFixed
import Definitions.hex_3d.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsGlobalElementValuationEqIdeleAtPlace
import Definitions.hex_a3.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AddCharInverseDifferentAndResidueSumEqZero
import Definitions.hex_e8.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HilbertHolomorphicInvariantIntegralTranslation
import Definitions.hex_44.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HeckeOperatorsCommuteOnAutomorphicForms
import Definitions.hex_4a.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BijectiveResidueUnitMulLift
import Definitions.hex_c4.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_ExistsIdele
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
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Af.GlobalFixedVectors
open scoped Matrix
open UpperTheory.V UpperTheory.V.Sd

theorem UpperTheory.V.Sd.holHk :
    UpperTheory.V.Sd.HolHk := by sorry
