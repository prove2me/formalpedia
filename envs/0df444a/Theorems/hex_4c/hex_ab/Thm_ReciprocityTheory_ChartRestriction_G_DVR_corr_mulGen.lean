-- Prove2me | Theorems.hex_4c.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_DVR_corr_mulGen
-- name    : ReciprocityTheory.ChartRestriction.G.DVR.corr_mulGen
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:42:17.739245+00:00
-- url     : https://prove2.me/theorems/4cabd47a-0f32-453c-8b99-c758b7c51370
-- title:
--   DVR: corr mul Gen
-- statement:
--   The DVR construction uses the corr mul Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/LBCorr.lean#L100-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/LBCorr.lean#L100-L114

import Definitions.hex_9c.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_HasGen
import Definitions.hex_ed.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThickTransComp
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y Z : Scheme.{0}} {L : LB X} {K K' K₂ K₂' : Type} [Fintype K] [Fintype K'] [Fintype K₂] [Fintype K₂']
  {φ : K → (Y ⟶ X)} {ε : K → ℤ} {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ}
  {φ₂ : K₂ → (Y ⟶ X)} {ε₂ : K₂ → ℤ} {φ₂' : K₂' → (Y ⟶ X)} {ε₂' : K₂' → ℤ}

theorem ReciprocityTheory.ChartRestriction.G.DVR.corr_mulGen {t : LB.Gen (LB.LinComb L φ ε)} {t' : LB.Gen (LB.LinComb L φ' ε')}
    {t₂ : LB.Gen (LB.LinComb L φ₂ ε₂)} {t₂' : LB.Gen (LB.LinComb L φ₂' ε₂')}
    (h : LB.Gen.Corr L φ ε φ' ε' t t') (h₂ : LB.Gen.Corr L φ₂ ε₂ φ₂' ε₂' t₂ t₂') :
    LB.Gen.Corr L _ _ _ _ (LB.mulGen L _ _ _ _ t t₂) (LB.mulGen L _ _ _ _ t' t₂') := by sorry
