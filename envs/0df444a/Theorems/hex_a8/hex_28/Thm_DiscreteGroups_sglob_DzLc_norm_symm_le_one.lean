-- Prove2me | Theorems.hex_a8.hex_28.Thm_DiscreteGroups_sglob_DzLc_norm_symm_le_one
-- name    : DiscreteGroups.sglob.DzLc.norm_symm_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:27:58.360428+00:00
-- url     : https://prove2.me/theorems/a8288b46-2291-4669-9577-a1b99d9f4ebd
-- title:
--   Dz Lc: norm symm le one
-- statement:
--   The Dz Lc construction uses the norm symm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcIso.lean#L15-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcIso.lean#L15-L54

import Mathlib
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_49.hex_7f.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzLc
variable {g : ℕ} [Fact g.Prime] {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

theorem DiscreteGroups.sglob.DzLc.norm_symm_le_one (i : ℚ_[g] ≃+* k) (hi : Continuous i) {x : k}
    (hx : x ∈ (ValuativeRel.valuation k).integer) : ‖i.symm x‖ ≤ 1 := by sorry
