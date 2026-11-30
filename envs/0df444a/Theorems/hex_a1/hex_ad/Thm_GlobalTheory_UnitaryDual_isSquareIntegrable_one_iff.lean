-- Prove2me | Theorems.hex_a1.hex_ad.Thm_GlobalTheory_UnitaryDual_isSquareIntegrable_one_iff
-- name    : GlobalTheory.UnitaryDual.isSquareIntegrable_one_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:54:08.327069+00:00
-- url     : https://prove2.me/theorems/a1ad3989-47d6-580b-8142-fc4ebaecf97a
-- title:
--   Unitary Dual: is Square Integrable one iff
-- statement:
--   The Unitary Dual construction uses the is Square Integrable one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsSquareIntegrableOfTrivial.lean#L26-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsSquareIntegrableOfTrivial.lean#L26-L38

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

theorem GlobalTheory.UnitaryDual.isSquareIntegrable_one_iff (c : IrrCl (GL (Fin 1) k)) :
    IsSquareIntegrable (⟨1, c⟩ : IrrGL k) ↔ IsUnitarisable (IrrGL.rep ⟨1, c⟩) := by sorry
