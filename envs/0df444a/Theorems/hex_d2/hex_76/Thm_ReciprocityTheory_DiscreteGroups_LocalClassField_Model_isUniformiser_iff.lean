-- Prove2me | Theorems.hex_d2.hex_76.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Model_isUniformiser_iff
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.Model.isUniformiser_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:47:48.180584+00:00
-- url     : https://prove2.me/theorems/d2768468-beb0-5896-9141-13642a504ed5
-- title:
--   Model: is Uniformiser iff
-- statement:
--   The Model construction uses the is Uniformiser iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportB.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportB.lean#L16-L16

import Mathlib
import Definitions.hex_31.hex_c8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportDefs
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_cf.hex_3d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBA
import Definitions.hex_66.hex_15.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBB
import Definitions.hex_a5.hex_13.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBC
import Definitions.hex_34.hex_92.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ValuativeRel Function
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime]
  (m : Model K p)

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.Model.isUniformiser_iff (π : Kˣ) : IsUniformiser K (π : K) ↔ vK p m.K' (m.eU π) = 1 := by sorry
