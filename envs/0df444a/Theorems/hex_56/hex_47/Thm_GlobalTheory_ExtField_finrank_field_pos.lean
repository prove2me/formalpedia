-- Prove2me | Theorems.hex_56.hex_47.Thm_GlobalTheory_ExtField_finrank_field_pos
-- name    : GlobalTheory.ExtField.finrank_field_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:10:56.597487+00:00
-- url     : https://prove2.me/theorems/5647b03e-eac0-59da-b5bd-45ba6f21eea0
-- title:
--   Ext Field: finrank field pos
-- statement:
--   The Ext Field construction uses the finrank field pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/OrdFracEqValuationInvOfIsLocalization.lean#L199-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/OrdFracEqValuationInvOfIsLocalization.lean#L199-L202

import Mathlib
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsDiscreteValuationRingLocalizationOfIsDedekindD
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OrdFracEqValuationInvOfIsLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module IsDiscreteValuationRing IsDedekindDomain TensorProduct Pointwise
universe u v
open GlobalTheory
open GlobalTheory.ExtField
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S]
  (L : Type*) [Field L] [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
  [IsScalarTower R K L] [IsScalarTower R S L]
include R S

theorem GlobalTheory.ExtField.finrank_field_pos : 0 < finrank K L := by sorry
