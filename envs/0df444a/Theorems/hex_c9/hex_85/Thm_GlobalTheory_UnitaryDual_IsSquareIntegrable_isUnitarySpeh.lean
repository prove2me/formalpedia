-- Prove2me | Theorems.hex_c9.hex_85.Thm_GlobalTheory_UnitaryDual_IsSquareIntegrable_isUnitarySpeh
-- name    : GlobalTheory.UnitaryDual.IsSquareIntegrable.isUnitarySpeh
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:53:29.525554+00:00
-- url     : https://prove2.me/theorems/c9859a55-e5c6-547f-ba28-9b7bdfdd0aa1
-- title:
--   Is Square Integrable: is Unitary Speh
-- statement:
--   The Is Square Integrable construction uses the is Unitary Speh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsSquareIntegrableOfTrivial.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsSquareIntegrableOfTrivial.lean#L40-L41

import Mathlib
import Definitions.hex_82.hex_71.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsSquareIntegrable_ca479af861b9c59c
import Definitions.hex_cd.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsComplementaryProductAbsPow_fc185338c5a132da
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Definitions.hex_6e.hex_96.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsSquareIntegrableOfTrivial_41026cddd03fe9ef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel MeasureTheory
open GlobalTheory GlobalTheory.UnitaryDual
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.UnitaryDual.IsSquareIntegrable.isUnitarySpeh {δ : IrrGL k} (h : IsSquareIntegrable δ) : IsUnitarySpeh δ := by sorry
