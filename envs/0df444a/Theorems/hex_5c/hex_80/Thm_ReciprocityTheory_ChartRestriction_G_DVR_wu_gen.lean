-- Prove2me | Theorems.hex_5c.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_wu_gen
-- name    : ReciprocityTheory.ChartRestriction.G.DVR.wu_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:54:56.061134+00:00
-- url     : https://prove2.me/theorems/5c80a0f3-1edf-4b3d-a6a6-e6fef5a4e91f
-- title:
--   DVR: wu gen
-- statement:
--   The DVR construction uses the wu gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/ProdIso.lean#L114-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/ProdIso.lean#L114-L140

import Definitions.hex_59.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_AppCompatGeneric
import Definitions.hex_dc.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubicalPullBaseChangeSt
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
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
variable {X Y : Scheme.{0}} {L M : LB X}

theorem ReciprocityTheory.ChartRestriction.G.DVR.wu_gen (w : LB.Iso L M) (hw : w.IsGen) {V : Y.Opens} {ψ : Y ⟶ X} {a a' : M.ι} {b b' : L.ι}
    (hV : V ≤ ψ ⁻¹ᵁ ((M.U a ⊓ L.U b) ⊓ (M.U a' ⊓ L.U b'))) :
    wu w V ψ a b = tr M V ψ a a' * (tr L V ψ b b')⁻¹ * wu w V ψ a' b' := by sorry
