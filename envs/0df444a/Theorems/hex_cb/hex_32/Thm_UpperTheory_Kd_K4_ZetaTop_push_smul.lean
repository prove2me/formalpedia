-- Prove2me | Theorems.hex_cb.hex_32.Thm_UpperTheory_Kd_K4_ZetaTop_push_smul
-- name    : UpperTheory.Kd.K4.ZetaTop.push_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T19:53:53.911152+00:00
-- url     : https://prove2.me/theorems/cb326795-8190-5070-a444-dcc9fadb668b
-- title:
--   Zeta Top: push smul
-- statement:
--   The Zeta Top construction uses the push smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/AdmissibleWeightedDataMonoCoef.lean#L82-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/AdmissibleWeightedDataMonoCoef.lean#L82-L86

import Definitions.hex_4f.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_Ml
import Definitions.hex_f9.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTameRelationProjected
import Definitions.hex_f9.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_SmoothedZetaClassHodgeTateLawStatement
import Definitions.hex_7d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubMulAddLeOfUltrametricReplace
import Definitions.hex_de.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormEqOneOfIsUnitToZModPow
import Definitions.hex_b8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefSpanFinset
import Definitions.hex_cd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZetaSystemExponentRaiseOfPrimePowSmul
import Definitions.hex_d9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ShCocWsumProps
import Definitions.hex_90.hex_38.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_AdmissibleWeightedDataMonoCoef
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_93.hex_64.Thm_GlobalTheory_KeyFam_SameLam_IsProd_push
import Theorems.hex_05.hex_6e.Thm_GlobalTheory_KeyIsoNormal_NormalIn_push
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.KA
open scoped Matrix MatrixGroups
open UpperTheory UpperTheory.Kd UpperTheory.Kd.K4 UpperTheory.Kd.K4.ZetaTop
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} {l : ℕ} [Fact l.Prime]

theorem UpperTheory.Kd.K4.ZetaTop.push_smul {Γ X X' R : Type*} [Fintype X'] [DecidableEq X] [CommRing R] (π : X' → X)
    (Y : Γ → X' → Fin 2 → R) (a : R) :
    GlobalTheory.KA.push π (fun s y => a • Y s y) = fun s y => a • GlobalTheory.KA.push π Y s y := by sorry
