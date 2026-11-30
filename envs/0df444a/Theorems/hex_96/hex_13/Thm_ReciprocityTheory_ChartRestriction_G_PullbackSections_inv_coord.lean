-- Prove2me | Theorems.hex_96.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_inv_coord
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.inv_coord
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:13:54.300586+00:00
-- url     : https://prove2.me/theorems/961327cf-d420-5322-92a5-e3c082fde3e5
-- title:
--   Pullback Sections: inv coord
-- statement:
--   The Pullback Sections construction uses the inv coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/TorusMatchPf.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/TorusMatchPf.lean#L50-L56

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (x : Frame X.Ψ r)

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.inv_coord (hx : X.IsOrtho x) (τ : X.Ψ) (hdet : (mat x τ).det ≠ 0) (w : Fin r → ℂ) (b : Fin r) :
    ((mat x τ)⁻¹.mulVec w) b = (sgn X.p0 b : ℂ) * hermC τ.1 X.Gm w (col (mat x τ) b) := by sorry
