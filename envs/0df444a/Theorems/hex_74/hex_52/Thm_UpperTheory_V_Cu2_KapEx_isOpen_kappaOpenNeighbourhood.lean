-- Prove2me | Theorems.hex_74.hex_52.Thm_UpperTheory_V_Cu2_KapEx_isOpen_kappaOpenNeighbourhood
-- name    : UpperTheory.V.Cu2.KapEx.isOpen_kappaOpenNeighbourhood
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T15:39:14.498582+00:00
-- url     : https://prove2.me/theorems/7452b155-049a-5045-920f-7e11797b2242
-- title:
--   Kap Ex: is Open kappa Open Neighbourhood
-- statement:
--   The Kap Ex construction uses the is Open kappa Open Neighbourhood property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FiniteOrderCongruences/PKapEx.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FiniteOrderCongruences/PKapEx.lean#L38-L40

import Definitions.hex_8c.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_TwistIne
import Definitions.hex_60.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_NotLtOfCoprime
import Definitions.hex_cd.hex_2b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormEqOne
import Definitions.hex_e3.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_PKapEx
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_8c.hex_ee.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_isOpen_kappaOpenNeighbourhood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N IsLocalRing Polynomial
open UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open UpperTheory.V.Cu
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Cu2
open UpperTheory.V.Cu2.KapEx

theorem UpperTheory.V.Cu2.KapEx.isOpen_kappaOpenNeighbourhood (l : ℕ) [Fact l.Prime] : IsOpen ((W l : Subgroup (Qbar l)ˣ) : Set (Qbar l)ˣ) := by sorry
