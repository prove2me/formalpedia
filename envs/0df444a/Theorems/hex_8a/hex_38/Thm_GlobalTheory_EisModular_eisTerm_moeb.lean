-- Prove2me | Theorems.hex_8a.hex_38.Thm_GlobalTheory_EisModular_eisTerm_moeb
-- name    : GlobalTheory.EisModular.eisTerm_moeb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:30:04.799567+00:00
-- url     : https://prove2.me/theorems/8a389c15-cd77-5088-8ed2-d7ed6274a702
-- title:
--   Eis Modular: eis Term moeb
-- statement:
--   The Eis Modular construction uses the eis Term moeb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDualIffLatM.lean#L169-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDualIffLatM.lean#L169-L188

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_1a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDualIffLatM
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped nonZeroDivisors
open NumberField Complex GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization GlobalTheory.RealMult GlobalTheory.LatJet
open GlobalTheory GlobalTheory.EisModular
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.EisModular.eisTerm_moeb {a b c d : F} (h : a * d - b * c = 1) {z : Emb F → ℂ} (hz : z ∈ halfSpace F) (k : ℕ)
    (σ : ℂ) (p : F × F) :
    eisTerm k σ (moeb a b c d z) p =
      (∏ τ, den c d z τ) ^ k * ((‖∏ τ, den c d z τ‖ : ℝ) : ℂ) ^ (2 * σ) * eisTerm k σ z (pairAct a b c d p) := by sorry
