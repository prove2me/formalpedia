-- Prove2me | Theorems.hex_52.hex_9d.Thm_DiscreteGroups_sglob_DzLc_exists_inc_eq
-- name    : DiscreteGroups.sglob.DzLc.exists_inc_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:23:29.232265+00:00
-- url     : https://prove2.me/theorems/529dc041-be71-5cc7-8445-24491e93b39b
-- title:
--   Dz Lc: exists inc eq
-- statement:
--   The Dz Lc construction uses the exists inc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcIso.lean#L56-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcIso.lean#L56-L83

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

theorem DiscreteGroups.sglob.DzLc.exists_inc_eq (i : ℚ_[g] ≃+* k) (hi : Continuous i) {n : ℕ} (k0 : GL (Fin n) k)
    (hk : k0 ∈ GLnLocal.integralGL k n) :
    ∃ κ : GL (Fin n) ℤ_[g], Matrix.GeneralLinearGroup.map i.toRingHom (GlobalTheory.GLp.inc g n κ) = k0 := by sorry
