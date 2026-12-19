-- Prove2me | Theorems.hex_be.hex_56.Thm_UpperTheory_Gal_Wt_top_of
-- name    : UpperTheory.Gal.Wt.top_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T02:07:18.12687+00:00
-- url     : https://prove2.me/theorems/be5603fb-01fd-5883-9fa3-7debd501e732
-- title:
--   Wt: top of
-- statement:
--   The Wt construction uses the top of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/WeightCharacters/TopOf.lean#L16-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/WeightCharacters/TopOf.lean#L16-L105

import Definitions.hex_85.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_WeightCharacters_DeltaNear
import Definitions.hex_8e.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_LacunaryBaseWeightAntitone
import Definitions.hex_ae.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PowValAdd
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvectorSmallSubFiniteEigenApproxInequalityStatement
import Definitions.hex_ef.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAlgebraicFormWeightLevelSmoothAtPlaceStatement
import Definitions.hex_65.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_WeightCharacters_TopOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_13.hex_bc.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_top_of
import Theorems.hex_4d.hex_32.Thm_Formalism_MainNotions_Lnk_Mod_top_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU GlobalTheory.Branching
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Wt
open UpperTheory.Gal.Gen UpperTheory.Gal.Int.Cong

theorem UpperTheory.Gal.Wt.top_of : FamEx → FamProj → FamWt → UpperTheory.Gal.Int.Cong.WtLacEx := by sorry
