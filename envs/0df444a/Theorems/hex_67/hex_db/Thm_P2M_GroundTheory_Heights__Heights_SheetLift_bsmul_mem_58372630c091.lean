-- Prove2me | Theorems.hex_67.hex_db.Thm_P2M_GroundTheory_Heights__Heights_SheetLift_bsmul_mem_58372630c091
-- name    : P2M_GroundTheory_Heights__Heights_SheetLift_bsmul_mem_58372630c091
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T04:38:07.005897+00:00
-- url     : https://prove2.me/theorems/67db9bbd-a601-4ae8-9155-189c78bc571b
-- title:
--   P2 M Ground Theory Heights  Heights Sheet Lift bsmul mem 58372630c091: P2 M Ground Theory Heights  Heights Sheet Lift bsmul mem 58372630c091
-- statement:
--   The P2 M Ground Theory Heights  Heights Sheet Lift bsmul mem 58372630c091 construction uses the P2 M Ground Theory Heights  Heights Sheet Lift bsmul mem 58372630c091 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSheetLift.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSheetLift.lean#L17-L29

import Mathlib
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSheetLift
import Definitions.hex_f8.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSheetLift
import Theorems.hex_fa.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eval_bsmul_of_isMultiHomog
import Theorems.hex_9f.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_prod_update_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomogIdeal mcPts segre IsSheet bsmul eval_bsmul_of_isMultiHomog
  prod_update_eq)
open GroundTheory.Heights₂.Heights.SheetLift
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_SheetLift_bsmul_mem_58372630c091 {P : Ideal (MRing ι)} (hP : IsMultiHomogIdeal P) {c : K → ℂ} (hc : ∀ k, c k ≠ 0)
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts P) : bsmul c z ∈ mcPts P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SheetLift».«bsmul_mem» := P2M_GroundTheory_Heights__Heights_SheetLift_bsmul_mem_58372630c091
