-- Prove2me | Theorems.hex_db.hex_50.Thm_GlobalTheory_EigWhole_lgOf_inr_eq_inl
-- name    : GlobalTheory.EigWhole.lgOf_inr_eq_inl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:26:03.235554+00:00
-- url     : https://prove2.me/theorems/db50a96d-054a-524c-a3eb-b891753ea105
-- title:
--   Eig Whole: lg Of inr eq inl
-- statement:
--   The Eig Whole construction uses the lg Of inr eq inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenAwayAgree.lean#L84-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenAwayAgree.lean#L84-L95

import Mathlib
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_13.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepInlEqInr
import Definitions.hex_ba.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenAwayAgree
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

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
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.EigWhole
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj IsDedekindDomain
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : Model Xo c β}

theorem GlobalTheory.EigWhole.lgOf_inr_eq_inl {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e) (a : ℕ → Bool)
    (R : Option ℝ) (k : ℕ) (z : Letter Dw) (hk : (letters Dw)[k]? = some z) (v : HeightOneSpectrum (𝓞 F))
    (ε : GlobalTheory.TrueGeo.Ext v) (y : GlobalTheory.TrueGeo.AlgPt Y.Y) (hv : ¬ resP v ∣ (NumberField.discr E).natAbs) :
    lgOf Y (Finsupp.single (a, R, .inr k) 1) v ε y =
      lgOf Y (Finsupp.single (a, R, .inl (z.1, (z.2 : ℕ))) 1) v ε y := by sorry
