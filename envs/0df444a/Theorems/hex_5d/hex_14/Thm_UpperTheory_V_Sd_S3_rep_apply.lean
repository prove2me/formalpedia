-- Prove2me | Theorems.hex_5d.hex_14.Thm_UpperTheory_V_Sd_S3_rep_apply
-- name    : UpperTheory.V.Sd.S3.rep_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T13:54:32.680285+00:00
-- url     : https://prove2.me/theorems/5d14ac2c-f781-5c79-a3ee-aed3f3c353fd
-- title:
--   S3: rep apply
-- statement:
--   The S3 construction uses the rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/AdjointLowWeight/SymmetricCubeSymplecticSimilitude.lean#L118-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/AdjointLowWeight/SymmetricCubeSymplecticSimilitude.lean#L118-L118

import Definitions.hex_f3.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_c8.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_AdjointLowWeight_SymmetricCubeSymplecticSimilitude
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_d2.hex_36.Thm_Formalism_IndefR_CxPass_In3_rep_apply
import Theorems.hex_63.hex_73.Thm_Formalism_IndefR_CxPass_In_rep_apply
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_da.hex_a8.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_rep
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_2b.hex_4b.Thm_GlobalTheory_LocalH1Finiteness_rep_apply
import Theorems.hex_e9.hex_cc.Thm_GlobalTheory_TateDualInv_rep_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.S3
variable {R R' : Type} [CommRing R] [CommRing R']
variable {u : R} (hu : 3 * u = 1)
include hu

theorem UpperTheory.V.Sd.S3.rep_apply {Γ : Type} [Group Γ] (δ : Γ →* Rˣ) (ρ : Γ →* M2 R) (g : Γ) : rep hu δ ρ g = (δ g : R) • s3 u (ρ g) := by sorry
