-- Prove2me | Theorems.hex_69.hex_95.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_avg_avg
-- name    : PositivityTheory.RgUd.Form.LeviSmoothness.alg.avg_avg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:29:33.07389+00:00
-- url     : https://prove2.me/theorems/6995deea-cf10-528b-aa57-63b44696f629
-- title:
--   alg: avg avg
-- statement:
--   The alg construction uses the avg avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/ColumnAlgebra/PiColElAdd.lean#L227-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/ColumnAlgebra/PiColElAdd.lean#L227-L241

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_41.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_ColumnAlgebra_PiColElAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.alg
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GL (Fin N) k) V)
variable {ψ h π}
variable {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}

theorem PositivityTheory.RgUd.Form.LeviSmoothness.alg.avg_avg (hB : Lv ψ h π s B) (ξ : Fin (m + 1) → k) {A A' : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A)
    (hA' : IsLat A') (hAA : A ≤ A') (v : V) :
    avg ψ h π ξ A' (avg ψ h π ξ A v) = avg ψ h π ξ A' v ∧ avg ψ h π ξ A (avg ψ h π ξ A' v) = avg ψ h π ξ A' v := by sorry
