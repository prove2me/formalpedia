-- Prove2me | Theorems.hex_b0.hex_df.Thm_GroundTheory_Global_range_ideleClassNorm_hilbertClassField
-- name    : GroundTheory.Global.range_ideleClassNorm_hilbertClassField
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:50:27.3733+00:00
-- url     : https://prove2.me/theorems/b0df1e6b-982d-539b-aa8f-7a3af930e45e
-- title:
--   Global: range idele Class Norm hilbert Class Field
-- statement:
--   The Global construction uses the range idele Class Norm hilbert Class Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/HilbertClassField.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/HilbertClassField.lean#L25-L29

import Mathlib
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped nonZeroDivisors
noncomputable section
universe u
variable (K : Type u) [Field K] [NumberField K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

theorem GroundTheory.Global.range_ideleClassNorm_hilbertClassField :
    (ideleClassNorm K (hilbertClassField K Ω)).range =
      (standardOpenSubgroup K).map (IdeleClassGroup.mk K) := by sorry
