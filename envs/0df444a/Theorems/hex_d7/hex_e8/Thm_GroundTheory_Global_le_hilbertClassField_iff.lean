-- Prove2me | Theorems.hex_d7.hex_e8.Thm_GroundTheory_Global_le_hilbertClassField_iff
-- name    : GroundTheory.Global.le_hilbertClassField_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:50:45.185484+00:00
-- url     : https://prove2.me/theorems/d7e890a5-32e1-55b0-8ae9-87b0521d8332
-- title:
--   Global: le hilbert Class Field iff
-- statement:
--   The Global construction uses the le hilbert Class Field iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/HilbertClassField.lean#L49-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/HilbertClassField.lean#L49-L67

import Mathlib
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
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

theorem GroundTheory.Global.le_hilbertClassField_iff (L : IntermediateField K Ω) [FiniteDimensional K L]
    [IsAbelianGalois K L] :
    L ≤ hilbertClassField K Ω ↔ IsUnramifiedEverywhere K L := by sorry
