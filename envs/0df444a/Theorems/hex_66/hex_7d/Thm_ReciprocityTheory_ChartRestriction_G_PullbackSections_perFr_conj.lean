-- Prove2me | Theorems.hex_66.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_perFr_conj
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.perFr_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:07:54.341543+00:00
-- url     : https://prove2.me/theorems/667db72b-c791-5cb7-beb5-14ab9b76040f
-- title:
--   Pullback Sections: per Fr conj
-- statement:
--   The Pullback Sections construction uses the per Fr conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/TorusMatchPf.lean#L304-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/TorusMatchPf.lean#L304-L317

import Definitions.hex_7a.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TorusPin
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_5f.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_EmbeddingHermitianPairs
import Definitions.hex_1c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TorusMatchPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexConjugate
attribute [local instance] Classical.propDecidable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
  {U : Unf Xo c σ r} (hU : IsUnf U) (hσ : GoodEmb c σ) {k : U.Comp} {x : (U.X k).dom}
  (W : UnfAt U k x) (A : ReciprocityTheory.ChartRestriction.G.I2.TorusAt (U.X k) x.1)

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.perFr_conj (X : Data E r) (y : Frame X.Ψ r) (v : Fin r → E) {ρ : E →+* ℂ} (h : ρ ∈ X.Ψ) (i : ℕ)
    (hi : i < X.p0) :
    perFr X y v (conjEmb ρ) i = hermC ρ X.Gm (col (mat y ⟨ρ, h⟩) ⟨X.p0 - 1 - i, by have := X.p0_le; omega⟩)
      (Data.emb ρ v) := by sorry
