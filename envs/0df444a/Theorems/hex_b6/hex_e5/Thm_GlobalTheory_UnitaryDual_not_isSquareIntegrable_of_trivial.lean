-- Prove2me | Theorems.hex_b6.hex_e5.Thm_GlobalTheory_UnitaryDual_not_isSquareIntegrable_of_trivial
-- name    : GlobalTheory.UnitaryDual.not_isSquareIntegrable_of_trivial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:53:30.321133+00:00
-- url     : https://prove2.me/theorems/b6e51623-e1e0-58b9-b3dc-4c98fa3c6a87
-- title:
--   Unitary Dual: not is Square Integrable of trivial
-- statement:
--   The Unitary Dual construction uses the not is Square Integrable of trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsSquareIntegrableOfTrivial.lean#L113-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsSquareIntegrableOfTrivial.lean#L113-L129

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

theorem GlobalTheory.UnitaryDual.not_isSquareIntegrable_of_trivial (c : IrrCl (GL (Fin 2) k)) (L : c.rep.V ≃ₗ[ℂ] ℂ)
    (e : ∀ g w, L (c.rep.ρ g w) = L w) : ¬ IsSquareIntegrable (⟨2, c⟩ : IrrGL k) := by sorry
