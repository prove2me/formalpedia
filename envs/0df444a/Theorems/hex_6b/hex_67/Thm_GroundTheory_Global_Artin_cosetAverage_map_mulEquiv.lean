-- Prove2me | Theorems.hex_6b.hex_67.Thm_GroundTheory_Global_Artin_cosetAverage_map_mulEquiv
-- name    : GroundTheory.Global.Artin.cosetAverage_map_mulEquiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:30.955945+00:00
-- url     : https://prove2.me/theorems/6b67ba9b-c5c2-58de-846a-8ec36fa0b922
-- title:
--   Artin: coset Average map mul Equiv
-- statement:
--   The Artin construction uses the coset Average map mul Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/InductionLocal.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/InductionLocal.lean#L22-L27

import Mathlib
import Definitions.hex_24.hex_e3.Def_GroundTheory_GlobalFields_Artin_InductionFrobenius
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_7d.hex_00.Def_GroundTheory_GlobalFields_Artin_InductionLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
variable {G Γ : Type*} [Group G] [Group Γ]

theorem GroundTheory.Global.Artin.cosetAverage_map_mulEquiv (e : G ≃* Γ) (J : Subgroup G) [Finite J] (F : G → ℂ) (g : G) :
    cosetAverage (J.map e.toMonoidHom) (F ∘ e.symm) (e g) = cosetAverage J F g := by sorry
