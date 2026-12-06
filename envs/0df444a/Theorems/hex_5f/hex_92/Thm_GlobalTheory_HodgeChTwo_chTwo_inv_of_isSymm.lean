-- Prove2me | Theorems.hex_5f.hex_92.Thm_GlobalTheory_HodgeChTwo_chTwo_inv_of_isSymm
-- name    : GlobalTheory.HodgeChTwo.chTwo_inv_of_isSymm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:58:58.583516+00:00
-- url     : https://prove2.me/theorems/5f92a900-a6bc-5792-b396-6e622c57c4d3
-- title:
--   Hodge Ch Two: ch Two inv of is Symm
-- statement:
--   The Hodge Ch Two construction uses the ch Two inv of is Symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoInvOfIsSymm.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoInvOfIsSymm.lean#L26-L37

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_77.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcExtensionTraceChernForms
import Definitions.hex_ae.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoInvOfIsSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
noncomputable section
open GlobalTheory GlobalTheory.HodgeChTwo
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem GlobalTheory.HodgeChTwo.chTwo_inv_of_isSymm {g : ℕ} {Y : E → Matrix (Fin g) (Fin g) ℂ} {z : E} (h : MContDiffAt 2 Y z)
    (hu : IsUnit (Y z).det) (hs : ∀ᶠ x in 𝓝 z, (Y x).IsSymm) (ξ₁ η₁ ξ₂ η₂ : E) :
    chTwo (fun x => (Y x)⁻¹) z ξ₁ η₁ ξ₂ η₂ = chTwo Y z ξ₁ η₁ ξ₂ η₂ := by sorry
