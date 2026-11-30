-- Prove2me | Theorems.hex_d5.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_emb_eq
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.UH.emb_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:15:25.577482+00:00
-- url     : https://prove2.me/theorems/d51f3ce4-97c3-4d40-bd01-5c5cec1994ec
-- title:
--   UH: emb eq
-- statement:
--   The UH construction uses the emb eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/UnitHmB.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/UnitHmB.lean#L56-L58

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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.UH.emb_eq (τ : X.Ψ) (hdet : (mat x τ).det ≠ 0) (v : Fin r → E) :
    Data.emb τ.1 v = (mat x τ).mulVec (cv X x τ v) := by sorry
