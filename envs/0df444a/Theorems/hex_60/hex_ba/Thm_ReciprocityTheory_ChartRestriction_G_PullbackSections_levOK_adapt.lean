-- Prove2me | Theorems.hex_60.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_levOK_adapt
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.levOK_adapt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:08:02.487318+00:00
-- url     : https://prove2.me/theorems/60bae4ba-00cd-556d-84ec-aad148108285
-- title:
--   Pullback Sections: lev OK adapt
-- statement:
--   The Pullback Sections construction uses the lev OK adapt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/ShortPlaceB.lean#L237-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/ShortPlaceB.lean#L237-L274

import Definitions.hex_e3.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlace
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_3d.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlaceB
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.levOK_adapt {D : D7} (hOff : PdOffRamD D) (T : Full D) (hF : LawsFull T) (j : ℕ) (hj : InR D j) {n : ℕ}
    (Λ : GenLat D.host.E n) (N : ℕ) (hTb : Λ.TrivAt (badN D)) (hLev : Λ.LevOK N (T.dδ j n).l₂.M)
    (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (p : ℕ) (hp : p ∈ ({2, D.host.q, D.host.d} : Finset ℕ))
    (hpl : (p : 𝓞 T.Q.c.F) ∈ la.asIdeal) :
    ∃ N' : ℕ, Λ.LevOK N' (T.dδ j n).l₂.M ∧ ((N' : 𝓞 T.Q.c.F) ∉ la.asIdeal) ∧ AdaptAt Λ la := by sorry
