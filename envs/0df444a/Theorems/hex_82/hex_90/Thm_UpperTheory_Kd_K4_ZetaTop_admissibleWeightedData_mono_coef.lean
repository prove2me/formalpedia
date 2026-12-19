-- Prove2me | Theorems.hex_82.hex_90.Thm_UpperTheory_Kd_K4_ZetaTop_admissibleWeightedData_mono_coef
-- name    : UpperTheory.Kd.K4.ZetaTop.admissibleWeightedData_mono_coef
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T19:53:59.903643+00:00
-- url     : https://prove2.me/theorems/829053a5-a0d9-5c01-87eb-64b2576ded6c
-- title:
--   Zeta Top: admissible Weighted Data mono coef
-- statement:
--   The Zeta Top construction uses the admissible Weighted Data mono coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/AdmissibleWeightedDataMonoCoef.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/AdmissibleWeightedDataMonoCoef.lean#L44-L50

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
import Theorems.hex_7c.hex_32.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_cw
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem UpperTheory.Kd.K4.ZetaTop.admissibleWeightedData_mono_coef {ι : Qbar l ≃+* ℂ} {e : ℕ} {g : Newform (2 * e + 1)} {A : ValuationSubring Ω} {W : R2 Ω l}
    {X : Tower Ω ε} {pr : X.Fn l → Fin 2 → Qbar l} {N : ℕ} [NeZero N] {cw : ZMod N → Qbar l} {c d : ℕ}
    {gm : (ZMod l)ˣ → SL(2, ℤ)} {ψ : ZMod l → Qbar l} {cf cf' : Coef l} (hle : cf.O ≤ cf'.O)
    (h : AdmWn ι e g A W X pr N cw c d gm ψ cf) : AdmWn ι e g A W X pr N cw c d gm ψ cf' := by sorry
