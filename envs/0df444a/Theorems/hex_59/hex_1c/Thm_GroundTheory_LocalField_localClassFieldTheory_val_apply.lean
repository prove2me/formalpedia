-- Prove2me | Theorems.hex_59.hex_1c.Thm_GroundTheory_LocalField_localClassFieldTheory_val_apply
-- name    : GroundTheory.LocalField.localClassFieldTheory_val_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T13:07:01.306122+00:00
-- url     : https://prove2.me/theorems/591cfa94-6bc1-5189-8786-b3969d8676ff
-- title:
--   Local Field: local Class Field Theory val apply
-- statement:
--   The Local Field construction uses the local Class Field Theory val apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalAxiom.lean#L177-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalAxiom.lean#L177-L179

import Mathlib
import Definitions.hex_b1.hex_3e.Def_GroundTheory_LocalFields_LocalAxiomDictionary
import Definitions.hex_a4.hex_eb.Def_GroundTheory_LocalFields_HerbrandLocal
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_db.hex_90.Def_GroundTheory_LocalFields_SeparableClosureValuation
import Definitions.hex_24.hex_44.Def_GroundTheory_LocalFields_LocalAxiom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

theorem GroundTheory.LocalField.localClassFieldTheory_val_apply (a : fixedModule Ωˣ (⊤ : Subgroup (Ω ≃ₐ[K] Ω))) :
    ((localClassFieldTheory K Ω).val a).toAdd = ((ord ((baseUnitsEquiv a : Kˣ) : K) : ℤ) : ℤ̂) := by sorry
