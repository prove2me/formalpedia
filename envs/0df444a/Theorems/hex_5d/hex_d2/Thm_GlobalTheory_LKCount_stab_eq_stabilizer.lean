-- Prove2me | Theorems.hex_5d.hex_d2.Thm_GlobalTheory_LKCount_stab_eq_stabilizer
-- name    : GlobalTheory.LKCount.stab_eq_stabilizer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:49:12.166693+00:00
-- url     : https://prove2.me/theorems/5dd215a0-2597-59ce-ba2d-e81870c12bc5
-- title:
--   LKCount: stab eq stabilizer
-- statement:
--   The LKCount construction uses the stab eq stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabEqStabilizer.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabEqStabilizer.lean#L60-L65

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_11.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabEqStabilizer
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKCount
variable {Γ G₁ G₂ : Type} [Group Γ] [Group G₁] [Group G₂]

theorem GlobalTheory.LKCount.stab_eq_stabilizer (ι₁ : Γ →* G₁) (ι₂ : Γ →* G₂) (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) (x : G₁ × G₂) :
    stab ι₁ ι₂ K₁ K₂ x = MulAction.stabilizer Γ (LeftCosets.mk (ι₁.prod ι₂) (K₁.prod K₂) x) := by sorry
