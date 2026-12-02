-- Prove2me | Theorems.hex_cd.hex_b4.Thm_GlobalTheory_cusp_pnorm_le_exp_neg_of_isIso
-- name    : GlobalTheory.cusp_pnorm_le_exp_neg_of_isIso
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:13:19.161136+00:00
-- url     : https://prove2.me/theorems/cdb46b9a-3ab6-508f-a992-d9faa1d81b08
-- title:
--   Global Theory: cusp pnorm le exp neg of is Iso
-- statement:
--   The Global Theory construction uses the cusp pnorm le exp neg of is Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CuspPnormLeExpNegOfIsIso.lean#L9-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CuspPnormLeExpNegOfIsIso.lean#L9-L142

import Mathlib
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPosLowerBoundNearMax
import Definitions.hex_99.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CuspPnormLeExpNegOfIsIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex Filter ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Topology Real
open GlobalTheory

theorem GlobalTheory.cusp_pnorm_le_exp_neg_of_isIso (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ)
    (X : Data E r) (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ) (v : Fin r → E) (hP : P ∈ X.SS la)
    (hξ : X.IsIso v) :
    ∃ C c : ℝ, 0 < c ∧ ∀ x ∈ X.dom, ∀ t : ℝ, 1 ≤ t → (∀ τ, t ≤ X.tt v x τ) →
      X.pnorm la P x ≤ C * Real.exp (-c * t) := by sorry
