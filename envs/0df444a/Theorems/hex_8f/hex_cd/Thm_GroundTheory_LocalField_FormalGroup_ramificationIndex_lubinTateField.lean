-- Prove2me | Theorems.hex_8f.hex_cd.Thm_GroundTheory_LocalField_FormalGroup_ramificationIndex_lubinTateField
-- name    : GroundTheory.LocalField.FormalGroup.ramificationIndex_lubinTateField
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:54:34.443416+00:00
-- url     : https://prove2.me/theorems/8fcd1a32-4181-54cf-a60d-edc953d67337
-- title:
--   Formal Group: ramification Index lubin Tate Field
-- statement:
--   The Formal Group construction uses the ramification Index lubin Tate Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTower.lean#L360-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTower.lean#L360-L365

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_de.hex_d3.Def_GroundTheory_LocalFields_UnitsBasic
import Definitions.hex_94.hex_bb.Def_GroundTheory_LocalFields_LubinTateTower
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
open IntermediateField
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsSepClosed Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]}

theorem GroundTheory.LocalField.FormalGroup.ramificationIndex_lubinTateField (hf : IsLubinTateSeries π f) {n : ℕ} (hn : 0 < n) :
    ramificationIndex K (lubinTateField Ω hπ hf n) =
      Module.finrank K (lubinTateField Ω hπ hf n) := by sorry
