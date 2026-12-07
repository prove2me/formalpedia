-- Prove2me | Theorems.hex_57.hex_1c.Thm_GlobalTheory_HeckeUChar_exists_hecke_of_heckeU
-- name    : GlobalTheory.HeckeUChar.exists_hecke_of_heckeU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:41:46.209772+00:00
-- url     : https://prove2.me/theorems/571cc45e-8c56-5d30-9b3a-0514a394b4fe
-- title:
--   Hecke UChar: exists hecke of hecke U
-- statement:
--   The Hecke UChar construction uses the exists hecke of hecke U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHeckeCharacterOfThetaModelCharacter.lean#L29-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHeckeCharacterOfThetaModelCharacter.lean#L29-L80

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_c6.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousPhaseAt
import Definitions.hex_d1.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousHeckeCharacterFinitePartStatement
import Definitions.hex_98.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharRestrictsEtaPowOfSignStatement
import Definitions.hex_82.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfThetaModelCharacter
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HeckeUChar
variable {D : D7}

theorem GlobalTheory.HeckeUChar.exists_hecke_of_heckeU : ∀ {D : D7} {N : ℕ} (c : HeckeU D N) (e : ℤ), (e = 1 ∨ e = -1) →
    ∃ χ : (AE D)ˣ →* Circle, IsHeckeChar D χ ∧ ResEta D χ N ∧ HasFinPart χ c e := by sorry
