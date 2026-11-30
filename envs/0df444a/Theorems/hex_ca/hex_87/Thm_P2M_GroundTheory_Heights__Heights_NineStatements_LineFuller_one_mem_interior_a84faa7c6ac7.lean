-- Prove2me | Theorems.hex_ca.hex_87.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_LineFuller_one_mem_interior_a84faa7c6ac7
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_LineFuller_one_mem_interior_a84faa7c6ac7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:29:30.206603+00:00
-- url     : https://prove2.me/theorems/ca87ebf2-bb36-5f51-8751-7ab70e8fcec5
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Line Fuller one mem interior a84faa7c6ac7: P2 M Ground Theory Heights  Heights Nine Statements Line Fuller one mem interior a84faa7c6ac7
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Line Fuller one mem interior a84faa7c6ac7 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Line Fuller one mem interior a84faa7c6ac7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/HodgeLength.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/HodgeLength.lean#L73-L76

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_ef.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_HodgeLength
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
open GroundTheory.Heights₂.Heights.NineStatements.LineFuller
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])

theorem P2M_GroundTheory_Heights__Heights_NineStatements_LineFuller_one_mem_interior_a84faa7c6ac7 :
    (fun _ => 1 : (Σ _ : Unit, Fin 2) → ℂ) ∈
      mcPts (mCoordIdeal (lineFuller II hII).y) \ (lineFuller II hII).Bd := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«LineFuller».«one_mem_interior» := P2M_GroundTheory_Heights__Heights_NineStatements_LineFuller_one_mem_interior_a84faa7c6ac7
