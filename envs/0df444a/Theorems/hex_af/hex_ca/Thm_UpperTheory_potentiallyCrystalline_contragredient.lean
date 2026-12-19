-- Prove2me | Theorems.hex_af.hex_ca.Thm_UpperTheory_potentiallyCrystalline_contragredient
-- name    : UpperTheory.potentiallyCrystalline_contragredient
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T11:03:01.699603+00:00
-- url     : https://prove2.me/theorems/afca479d-5daa-57ed-b5cd-e308f1f63355
-- title:
--   Upper Theory: potentially Crystalline contragredient
-- statement:
--   The Upper Theory construction uses the potentially Crystalline contragredient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/DotProductSymmetry/PotentiallyCrystallineContragredient.lean#L32-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/DotProductSymmetry/PotentiallyCrystallineContragredient.lean#L32-L55

import Definitions.hex_08.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LevelIso
import Definitions.hex_a7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiedIsCrysDual
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariant
import Definitions.hex_ee.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingsRegularPhiSurjectiveFilStatement
import Definitions.hex_bd.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_DotProductSymmetry_PotentiallyCrystallineContragredient
import Theorems.hex_49.hex_d1.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_transpose
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_a5.hex_82.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_transpose
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp

theorem UpperTheory.potentiallyCrystalline_contragredient :
    ∀ {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
        (r r' : G F Ω →* GL (Fin n) (Qbar l)) (A : ValuationSubring Ω),
        (∀ s, (r' s).val = ((r s)⁻¹).val.transpose) → UpperTheory.V.Af.PotCrysAt r A → UpperTheory.V.Af.PotCrysAt r' A := by sorry
