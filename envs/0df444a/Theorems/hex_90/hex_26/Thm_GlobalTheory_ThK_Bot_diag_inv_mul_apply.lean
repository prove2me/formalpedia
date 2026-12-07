-- Prove2me | Theorems.hex_90.hex_26.Thm_GlobalTheory_ThK_Bot_diag_inv_mul_apply
-- name    : GlobalTheory.ThK.Bot.diag_inv_mul_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:47:57.261945+00:00
-- url     : https://prove2.me/theorems/90262c61-7c5b-5879-a081-c5cd82137d9a
-- title:
--   Bot: diag inv mul apply
-- statement:
--   The Bot construction uses the diag inv mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionLatticeSupport.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionLatticeSupport.lean#L33-L40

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

theorem GlobalTheory.ThK.Bot.diag_inv_mul_apply {ϖ : Fv F v} (hϖ : ϖ ≠ 0) (e : Fin n → ℤ) {T : GL (Fin n) (Fv F v)}
    (hT : T.1 = Matrix.diagonal (fun i => ϖ ^ e i)) (M : Matrix (Fin n) (Fin d) (Fv F v)) (i : Fin n) (j : Fin d) :
    ((T⁻¹).1 * M) i j = ϖ ^ (-e i) * M i j := by sorry
