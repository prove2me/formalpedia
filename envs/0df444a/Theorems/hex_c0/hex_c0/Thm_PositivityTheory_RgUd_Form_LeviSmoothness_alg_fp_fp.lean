-- Prove2me | Theorems.hex_c0.hex_c0.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_fp_fp
-- name    : PositivityTheory.RgUd.Form.LeviSmoothness.alg.fp_fp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:58:37.918586+00:00
-- url     : https://prove2.me/theorems/c0c03df1-ea56-55a7-bdb1-f8c6538785aa
-- title:
--   alg: fp fp
-- statement:
--   The alg construction uses the fp fp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/ColumnAlgebra/PiColElAdd.lean#L140-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/ColumnAlgebra/PiColElAdd.lean#L140-L148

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

theorem PositivityTheory.RgUd.Form.LeviSmoothness.alg.fp_fp (ξ : Fin (m + 1) → k) {A : AddSubgroup (Fin (m + 1) → k)}
    (p q : AddSubgroup (Fin (m + 1) → k) × Finset (Fin (m + 1) → k)) (hp : ∀ t ∈ p.2, t ∈ A) (hcp : 0 < p.2.card)
    (hH : ∀ a ∈ q.1, ψ (ξ ⬝ᵥ a) = 1) (hT : ∀ t ∈ q.2, t ∈ A) (htr : ∀ a ∈ A, ∃! t, t ∈ q.2 ∧ a - t ∈ q.1) (x : V)
    (hx : ∀ a ∈ q.1, π (colEl k m N h a) x = x) : fp ψ h π ξ q (fp ψ h π ξ p x) = fp ψ h π ξ q x := by sorry
