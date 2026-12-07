-- Prove2me | Theorems.hex_5e.hex_d1.Thm_GlobalTheory_ThK_Bot_intMat_kgl_mul_iff
-- name    : GlobalTheory.ThK.Bot.intMat_kgl_mul_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:47:52.597495+00:00
-- url     : https://prove2.me/theorems/5ed198e9-c8fa-5f06-a755-7c1a8bf4a17c
-- title:
--   Bot: int Mat kgl mul iff
-- statement:
--   The Bot construction uses the int Mat kgl mul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionLatticeSupport.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionLatticeSupport.lean#L24-L31

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_07.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionLatticeSupport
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n d : ℕ}

theorem GlobalTheory.ThK.Bot.intMat_kgl_mul_iff {k : GL (Fin n) (Fv F v)} (hk : k ∈ KGL v n) (M : Matrix (Fin n) (Fin d) (Fv F v)) :
    (∀ i j, (k.1 * M) i j ∈ v.adicCompletionIntegers F) ↔ ∀ i j, M i j ∈ v.adicCompletionIntegers F := by sorry
