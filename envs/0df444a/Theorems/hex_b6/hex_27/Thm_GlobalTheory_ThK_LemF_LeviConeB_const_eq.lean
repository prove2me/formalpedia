-- Prove2me | Theorems.hex_b6.hex_27.Thm_GlobalTheory_ThK_LemF_LeviConeB_const_eq
-- name    : GlobalTheory.ThK.LemF.LeviConeB.const_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:42:06.96979+00:00
-- url     : https://prove2.me/theorems/b6276a95-e85e-5d54-b040-6caaaf8c6772
-- title:
--   Levi Cone B: const eq
-- statement:
--   The Levi Cone B construction uses the const eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalPartIdentity.lean#L58-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalPartIdentity.lean#L58-L79

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_7f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsECAUnits
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarMemIdelesAtOfIsLevi
import Definitions.hex_6f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateEmbeddingCharacterInverse
import Definitions.hex_51.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartStabilizerStatement
import Definitions.hex_2f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLocalPartTripleIdentityStatement
import Definitions.hex_4a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartIdentity
import Theorems.hex_54.hex_22.Thm_GlobalTheory_SigmaConj_OdeSer_const_eq
import Theorems.hex_cd.hex_35.Thm_GlobalTheory_UnitaryTheta_Constant_const_eq
import Theorems.hex_fe.hex_46.Thm_PI_MultFromLatWork_const_eq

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.LeviConeB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.LemF.LeviConeB.const_eq (X : Chars F E) (a b : ℕ) (hlt : b + 2 < a) (hev : Even (a + (b + 2))) (t : (AE F E)ˣ) :
    fac X.α ((b : ℝ) / 2) t * (X.ν t : ℂ)⁻¹ * ((absE F E t : ℝ) : ℂ) ^ ((a - (b + 2)) / 2 + 1) =
      fac X.β ((a : ℝ) / 2) t := by sorry
