-- Prove2me | Theorems.hex_93.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_tring
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_tring
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:08:50.91754+00:00
-- url     : https://prove2.me/theorems/93307ce9-685e-52e3-8017-c210b97f48eb
-- title:
--   Pullback Sections: wtf A tring
-- statement:
--   The Pullback Sections construction uses the wtf A tring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/WtFieldPfA.lean#L15-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/WtFieldPfA.lean#L15-L62

import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_9f.hex_1a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameProofs
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {K : Type} [Field K]

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_tring (p : TRing K) {S : Type} [Field S] [Algebra K S] (φ : p.R →ₐ[K] S) {J : Type} [Fintype J]
    (g : J → S) :
    ∃ (r : TRing K) (α : p.R →ₐ[K] r.R) (χ : r.R →ₐ[K] S) (gr : J → r.R),
      Function.Injective χ ∧ χ.comp α = φ ∧ ∀ j, χ (gr j) = g j := by sorry
