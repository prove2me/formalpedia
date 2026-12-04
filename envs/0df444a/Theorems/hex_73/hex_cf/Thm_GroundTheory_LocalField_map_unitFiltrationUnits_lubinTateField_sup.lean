-- Prove2me | Theorems.hex_73.hex_cf.Thm_GroundTheory_LocalField_map_unitFiltrationUnits_lubinTateField_sup
-- name    : GroundTheory.LocalField.map_unitFiltrationUnits_lubinTateField_sup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:17:21.748697+00:00
-- url     : https://prove2.me/theorems/73cf190d-a5af-5743-83c2-779ec89eeac0
-- title:
--   Local Field: map unit Filtration Units lubin Tate Field sup
-- statement:
--   The Local Field construction uses the map unit Filtration Units lubin Tate Field sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorReciprocity.lean#L120-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorReciprocity.lean#L120-L143

import Mathlib
import Definitions.hex_05.hex_7c.Def_GroundTheory_LocalFields_ConductorLubinTate
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GroundTheory.LocalField.FormalGroup GroundTheory.LocalField.Abstract
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω] [IsSepClosed Ω]
  {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]} (hf : IsLubinTateSeries π f)
attribute [local instance] isDiscreteModule_units
variable {n : ℕ} (hn : 0 < n) {E : IntermediateField K Ω} [FiniteDimensional K E] [IsGalois K E]
  (hE : IsUnramifiedSubextension E)
include hn hE

theorem GroundTheory.LocalField.map_unitFiltrationUnits_lubinTateField_sup
    [IsAbelianGalois K (lubinTateField Ω hπ hf n ⊔ E : IntermediateField K Ω)] (j : ℕ) :
    (unitFiltrationUnits K j).map ((restrictAb (lubinTateField Ω hπ hf n ⊔ E)
        (le_maximalAbelianExtension _)).comp (localArtinMap K Ω)) =
      upperRamificationGroup K (lubinTateField Ω hπ hf n ⊔ E : IntermediateField K Ω) j := by sorry
