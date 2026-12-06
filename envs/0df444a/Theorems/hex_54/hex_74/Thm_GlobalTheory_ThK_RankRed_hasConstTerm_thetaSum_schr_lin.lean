-- Prove2me | Theorems.hex_54.hex_74.Thm_GlobalTheory_ThK_RankRed_hasConstTerm_thetaSum_schr_lin
-- name    : GlobalTheory.ThK.RankRed.hasConstTerm_thetaSum_schr_lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:34:47.500964+00:00
-- url     : https://prove2.me/theorems/5474553b-73d2-58dd-a018-a4f3282d367f
-- title:
--   Rank Red: has Const Term theta Sum schr lin
-- statement:
--   The Rank Red construction uses the has Const Term theta Sum schr lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasConstTermThetaSumSchrLin.lean#L16-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasConstTermThetaSumSchrLin.lean#L16-L102

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
import Definitions.hex_82.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasConstTermConst
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_0d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasConstTermThetaSumSchrLin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.RankRed

theorem GlobalTheory.ThK.RankRed.hasConstTerm_thetaSum_schr_lin : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ (κ₁ κ : Type) [Fintype κ₁] [Fintype κ] (j : κ₁ → κ), Function.Injective j →
    ∀ (d : ℕ) (q : (Fin d → AE F E) →ₗ[AF F] (κ → AF F)), (∀ z k, q z (j k) = 0) →
    (∀ η : κ → AF F, (∀ k, η (j k) = 0) → ∃ z, q z = η) →
    (∀ z : Fin d → E, ∃ y : κ → F, q (incV F z) = fun k => algebraMap F (AF F) (y k)) →
    ∀ Φ ∈ schA F κ, GlobalTheory.ThK.RankRed.HasConstTerm (Set.range (incV F : (Fin d → E) → Fin d → AE F E))
      (fun z => thetaSum F (schr ψ (0, q z) Φ)) (thetaSum F (fun y : κ₁ → AF F => Φ (Function.extend j y 0))) := by sorry
