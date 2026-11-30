-- Prove2me | Theorems.hex_89.hex_65.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_fp_sum
-- name    : PositivityTheory.RgUd.Form.LeviSmoothness.alg.fp_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:07:06.522127+00:00
-- url     : https://prove2.me/theorems/8965e130-68e1-5eaa-b235-8b03d3d41630
-- title:
--   alg: fp sum
-- statement:
--   The alg construction uses the fp sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/ColumnAlgebra/PiColElAdd.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/ColumnAlgebra/PiColElAdd.lean#L48-L55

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

theorem PositivityTheory.RgUd.Form.LeviSmoothness.alg.fp_sum (s : Finset (Fin (m + 1) → k)) (ξ : Fin (m + 1) → k)
    (p : AddSubgroup (Fin (m + 1) → k) × Finset (Fin (m + 1) → k)) (x : V) :
    fp ψ h π ξ p (∑ t ∈ s, (starRingEnd ℂ ((ψ (ξ ⬝ᵥ t) : Circle) : ℂ)) • π (colEl k m N h t) x) =
      ∑ t ∈ s, (starRingEnd ℂ ((ψ (ξ ⬝ᵥ t) : Circle) : ℂ)) • fp ψ h π ξ p (π (colEl k m N h t) x) := by sorry
