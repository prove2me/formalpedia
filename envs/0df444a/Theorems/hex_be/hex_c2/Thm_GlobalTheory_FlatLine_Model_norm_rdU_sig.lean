-- Prove2me | Theorems.hex_be.hex_c2.Thm_GlobalTheory_FlatLine_Model_norm_rdU_sig
-- name    : GlobalTheory.FlatLine.Model.norm_rdU_sig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:15:25.010394+00:00
-- url     : https://prove2.me/theorems/bec23b8a-1ed7-5aa4-89e3-5d8c57de20d6
-- title:
--   Model: norm rd U sig
-- statement:
--   The Model construction uses the norm rd U sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotFlatExistsOfIsEmpty.lean#L76-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotFlatExistsOfIsEmpty.lean#L76-L96

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_67.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNumberFieldPoint
import Definitions.hex_a3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsUnf
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_f4.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotFlatExistsOfIsEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatLine GlobalTheory.FlatLine.Model
open NumberField IsDedekindDomain Module AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.AllWt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ}

theorem GlobalTheory.FlatLine.Model.norm_rdU_sig (hU : ∀ σ, GoodEmb c σ → IsUnf (U σ)) {Z : Comp Xo c} {τ : Psi H} (s : FlatSec U x Z τ)
    (σ : c.F →+* ℂ) (k : (U (goodOf c σ)).Comp) :
    ∃ (hτ : relab c (goodOf c σ) τ.1 ∈ ((U (goodOf c σ)).X k).Ψ) (a : ℝ), 0 < a ∧ ∀ y,
      (⟨k, y⟩ : Σ k, Frame ((U (goodOf c σ)).X k).Ψ r) ∈ framesOn (U (goodOf c σ)) Z →
        ‖rdU (U (goodOf c σ)) s.sig k y‖ = a * ‖horizGen ⟨_, hτ⟩ y‖ := by sorry
