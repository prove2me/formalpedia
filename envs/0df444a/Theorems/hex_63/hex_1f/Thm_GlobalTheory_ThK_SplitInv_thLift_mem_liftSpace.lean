-- Prove2me | Theorems.hex_63.hex_1f.Thm_GlobalTheory_ThK_SplitInv_thLift_mem_liftSpace
-- name    : GlobalTheory.ThK.SplitInv.thLift_mem_liftSpace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:40:40.994501+00:00
-- url     : https://prove2.me/theorems/631f2352-c96c-59bd-ae2d-fe96d2d07321
-- title:
--   Split Inv: th Lift mem lift Space
-- statement:
--   The Split Inv construction uses the th Lift mem lift Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThLiftMemLiftSpace.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThLiftMemLiftSpace.lean#L98-L102

import Mathlib
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.ThK.SplitInv.thLift_mem_liftSpace (om : Rep σ X W) (Φ : (Fin n × Fin d → AF F) → ℂ) (μ : Measure (UA σ W.J))
    (𝓕 : Set (UA σ W.J)) (f : UA σ W.J → ℂ) (v : Pl F) : thLift om Φ μ 𝓕 f ∈ liftSpace om Φ μ 𝓕 f v := by sorry
