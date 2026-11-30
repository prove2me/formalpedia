-- Prove2me | Theorems.hex_80.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_nonempty_unfAt
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.nonempty_unfAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:28:00.525333+00:00
-- url     : https://prove2.me/theorems/80df1147-9dbf-5d77-a243-9fe1f16d12af
-- title:
--   Pullback Sections: nonempty unf At
-- statement:
--   The Pullback Sections construction uses the nonempty unf At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/NonemptyUnitAt.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/NonemptyUnitAt.lean#L52-L56

import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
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
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.nonempty_unfAt {U : Unf Xo c σ r} (h : IsUnf U) (k : U.Comp) (x : (U.X k).dom) :
    Nonempty (UnfAt U k x) := by sorry
