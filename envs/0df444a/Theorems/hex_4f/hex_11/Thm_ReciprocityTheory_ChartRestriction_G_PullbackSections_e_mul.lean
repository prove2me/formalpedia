-- Prove2me | Theorems.hex_4f.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_e_mul
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.e_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:13:48.356529+00:00
-- url     : https://prove2.me/theorems/4f111504-1bab-5690-9a29-aac8b0233cc3
-- title:
--   Pullback Sections: e mul
-- statement:
--   The Pullback Sections construction uses the e mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/TorusMatchPf.lean#L64-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/TorusMatchPf.lean#L64-L117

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r} {x : Frame X.Ψ r}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.e_mul (A : ReciprocityTheory.ChartRestriction.G.I2.TorusAt X x) (hx : X.IsOrtho x) (hdet : ∀ τ : X.Ψ, (mat x τ).det ≠ 0)
    (τ : X.Ψ) (a : Fin r) :
    A.e τ a = ((sgn X.p0 a : ℂ) * hermC τ.1 X.Gm (A.e τ a) (col (mat x τ) a)) • col (mat x τ) a := by sorry
