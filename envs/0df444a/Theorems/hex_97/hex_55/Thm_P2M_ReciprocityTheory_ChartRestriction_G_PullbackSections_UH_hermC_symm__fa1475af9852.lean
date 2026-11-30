-- Prove2me | Theorems.hex_97.hex_55.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_hermC_symm__fa1475af9852
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_hermC_symm__fa1475af9852
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:40:55.81671+00:00
-- url     : https://prove2.me/theorems/9755fa01-43bb-5607-a2fc-5b14903200f6
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Pullback Sections UH herm C symm  fa1475af9852: P2 M Reciprocity Theory Chart Restriction G Pullback Sections UH herm C symm  fa1475af9852
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Pullback Sections UH herm C symm  fa1475af9852 construction uses the P2 M Reciprocity Theory Chart Restriction G Pullback Sections UH herm C symm  fa1475af9852 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/UnitHmB.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/UnitHmB.lean#L26-L33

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

theorem P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_hermC_symm__fa1475af9852 (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (hG : ∀ a b, cc (G a b) = G b a)
    (u v : Fin r → ℂ) : hermC τ G u v = conj (hermC τ G v u) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«PullbackSections».«UH».«hermC_symm'» := P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_hermC_symm__fa1475af9852
