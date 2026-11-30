-- Prove2me | Theorems.hex_50.hex_54.Thm_GlobalTheory_AssocDescent_exists_local_unit
-- name    : GlobalTheory.AssocDescent.exists_local_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:14:52.84277+00:00
-- url     : https://prove2.me/theorems/5054e731-bbba-5048-a356-8581ccb4fe1e
-- title:
--   Assoc Descent: exists local unit
-- statement:
--   The Assoc Descent construction uses the exists local unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/LbIsoOfAssociatedGermsFlat.lean#L50-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/LbIsoOfAssociatedGermsFlat.lean#L50-L71

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_2f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoOfAssociatedGermsFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AssocDescent
variable {X Y : Scheme.{0}}

theorem GlobalTheory.AssocDescent.exists_local_unit [IsIntegral X] {V : X.Opens} (a b : Γ(X, V)) (x : X) (hx : x ∈ V)
    (h : Associated (gs (𝟙 X) x V a) (gs (𝟙 X) x V b)) :
    ∃ (W : X.Opens) (_ : W ≤ V) (_ : x ∈ W) (u : Γ(X, W)ˣ),
      ∀ y ∈ W, gs (𝟙 X) y V b = (gm (𝟙 X) y W u).val * gs (𝟙 X) y V a := by sorry
