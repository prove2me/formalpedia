-- Prove2me | Theorems.hex_49.hex_90.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RamifiedPlaceAnyLevel_RamPlaceAnyLevel_cover
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.RamifiedPlaceAnyLevel.RamPlaceAnyLevel.cover
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:44:15.80797+00:00
-- url     : https://prove2.me/theorems/4990ad61-ec26-5535-928c-9a6981756fed
-- title:
--   Ram Place Any Level: cover
-- statement:
--   The Ram Place Any Level construction uses the cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GoodPlaces/RamifiedPlaceAnyLevel.lean#L85-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GoodPlaces/RamifiedPlaceAnyLevel.lean#L85-L99

import Mathlib
import Definitions.hex_e3.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlace
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_d4.hex_85.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SlopeTestRemainingChoices
import Definitions.hex_3a.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_RamifiedPlaceAnyLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RamifiedPlaceAnyLevel
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections

theorem GlobalTheory.IndefiniteRowSideFullHecke.RamifiedPlaceAnyLevel.RamPlaceAnyLevel.cover (hG : RamPlaceAnyLevel) (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j)
    [StarRing (𝓞 D.host.E)] (hs : ∀ a : 𝓞 D.host.E, star a = T.Q.H.bar a)
    (l₂ : Level T.Q.H) (Xo₂ : Moduli (T.Q.Dw j) l₂) (c₂ : Coeff l₂) (hF : c₂.F = T.Q.c.F)
    (Tc : CDVR) (io : c₂.F →+* Tc.Fr) (yI : IntFr Xo₂ c₂ Tc io) (e : ℕ) (la : HeightOneSpectrum (𝓞 T.Q.c.F))
    (ho : OverLa la Tc.V (io.comp (IntermediateField.equivOfEq hF.symm : T.Q.c.F →+* c₂.F)) e) (hy : yI.IsAlg)
    (p : ℕ) (hp : p ∈ D.host.condN.primeFactors) (hpl : (p : 𝓞 T.Q.c.F) ∈ la.asIdeal)
    (C : IntegralChartA3 Xo₂ c₂ Tc io yI) (k : ℕ) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ)
    (P : MvPolynomial (LtN (T.Q.Dw j) n) Tc.Fr) (hP : P ∈ FFV (Dw := T.Q.Dw j) Tc a n)
    (f : Fin n → Germ.PS Tc.Fr 1 (chD C.ch)) (hf : ∀ b, IsIntPS Tc (f b)) :
    (((-(((vLa la (p : T.Q.c.F) : ℤ) : ℝ) * D.host.vdH p * (Formalism.L2.Pj.DF (T.Q.Dw j) a : ℝ) / 2)) : ℝ) : EReal) ≤
      nval Tc.V e (harmVal C k P f) := by sorry
