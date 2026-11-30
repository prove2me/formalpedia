-- Prove2me | Theorems.hex_66.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_hermC_col_emb
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.UH.hermC_col_emb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:11.47732+00:00
-- url     : https://prove2.me/theorems/668dc772-91d5-58e4-b104-ae5b9631fd19
-- title:
--   UH: herm C col emb
-- statement:
--   The UH construction uses the herm C col emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/UnitHmB.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/UnitHmB.lean#L69-L73

import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_61.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (x : Frame X.Ψ r)

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.UH.hermC_col_emb (hx : X.IsOrtho x) (τ : X.Ψ) (hdet : (mat x τ).det ≠ 0) (v : Fin r → E) (b : Fin r) :
    hermC τ.1 X.Gm (col (mat x τ) b) (Data.emb τ.1 v) = ((sgn X.p0 (b : ℕ) : ℝ) : ℂ) * conj (cv X x τ v b) := by sorry
