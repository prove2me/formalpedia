-- Prove2me | Theorems.hex_7c.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Model_isGalIso_galIso
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.Model.isGalIso_galIso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:27:03.347433+00:00
-- url     : https://prove2.me/theorems/7c81469e-aa13-5c12-8ecb-ebb15cd94fef
-- title:
--   Model: is Gal Iso gal Iso
-- statement:
--   The Model construction uses the is Gal Iso gal Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportBB.lean#L92-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportBB.lean#L92-L94

import Mathlib
import Definitions.hex_cf.hex_3d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBA
import Definitions.hex_66.hex_15.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBB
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
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] {p : ℕ} [Fact p.Prime] (m : Model K p)

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.Model.isGalIso_galIso : m.IsGalIso m.galIso := by sorry
