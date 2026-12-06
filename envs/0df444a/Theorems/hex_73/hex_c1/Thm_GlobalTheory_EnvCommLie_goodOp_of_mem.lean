-- Prove2me | Theorems.hex_73.hex_c1.Thm_GlobalTheory_EnvCommLie_goodOp_of_mem
-- name    : GlobalTheory.EnvCommLie.goodOp_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:05:22.649262+00:00
-- url     : https://prove2.me/theorems/73c17f0d-978f-538c-8b9d-8e048ecb57c0
-- title:
--   Env Comm Lie: good Op of mem
-- statement:
--   The Env Comm Lie construction uses the good Op of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EnvelopingActionCommutesTranslation.lean#L160-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EnvelopingActionCommutesTranslation.lean#L160-L166

import Mathlib
import Definitions.hex_5d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvRepAllEnvIncl
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_8b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology TensorProduct
open GlobalTheory GlobalTheory.EnvCommLie
open GlobalTheory.SmoothForms
variable {𝔸 L G : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [Group G] {σ : 𝔸 →ₗ[ℝ] 𝔸} {j : L →ₗ[ℝ] 𝔸} {s : 𝔸 → G}

theorem GlobalTheory.EnvCommLie.goodOp_of_mem (H : IsLieData σ j s) (hl : HasLog σ j) {A : Module.End ℂ (smSub (expMap j s))}
    (hA : A ∈ Algebra.adjoin ℂ (Set.range (derOp H hl))) : GoodOp σ j s A := by sorry
