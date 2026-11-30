-- Prove2me | Theorems.hex_d4.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_shortValInt_of
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.shortValInt_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:28:34.212125+00:00
-- url     : https://prove2.me/theorems/d4318404-9b39-531f-b445-68a63cdfc1e5
-- title:
--   Pullback Sections: short Val Int of
-- statement:
--   The Pullback Sections construction uses the short Val Int of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/ShortPlaceB.lean#L163-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/ShortPlaceB.lean#L163-L189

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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.shortValInt_of (hV : ShortValChartSt) (hCI : ChartValueIntegralAnyLevel) (D : D7) (T : Full D) (hF : LawsFull T)
    (j : ℕ) (hj : InR D j) (w : WeightFamilies.Wt D j) (g : T.toTop.R j) (Λ : GenLat D.host.E w.n) (N : ℕ)
    (x0 : Fin w.n → (T.Q.Dw j).La) (P : MvPolynomial (LtN (T.Q.Dw j) w.n) T.Q.c.F)
    (hsec : g ∈ sec (T.Q.Xo j) T.Q.c (wtA w) w.n) (hU : Λ.Unimod) (hTb : Λ.TrivAt (badN D))
    (hTl : Λ.TrivAt (T.dδ j w.n).l₂.M) (hLev : Λ.LevOK N (T.dδ j w.n).l₂.M)
    (hAdm : AdmX (l := T.Q.l) (decide (w.n = D.R.nV)) x0) (hP : P ∈ harmL T.Q.c Λ (wtA w))
    (hR : IsShortRule (T.Q.Xo j) T.Q.c (T.dδ j w.n) Λ N x0 P g)
    (Tc : CDVR) (io : T.Q.c.F →+* Tc.Fr) (yI : IntFr (T.Q.Xo j) T.Q.c Tc io) (e : ℕ)
    (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (ho : OverLa la Tc.V io e) (hy : yI.IsAlg)
    (hbad : ∀ p ∈ ({2, D.host.q, D.host.d} : Finset ℕ), ((p : 𝓞 T.Q.c.F) ∉ la.asIdeal))
    (hN : (N : 𝓞 T.Q.c.F) ∉ la.asIdeal) (hA : AdaptAt Λ la) : 0 ≤ nval Tc.V e (evI yI g) := by sorry
