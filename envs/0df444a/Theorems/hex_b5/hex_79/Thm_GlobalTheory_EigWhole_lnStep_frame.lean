-- Prove2me | Theorems.hex_b5.hex_79.Thm_GlobalTheory_EigWhole_lnStep_frame
-- name    : GlobalTheory.EigWhole.lnStep_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:38:17.349428+00:00
-- url     : https://prove2.me/theorems/b579221e-7780-53a5-b4c1-c30a3ab6dbb5
-- title:
--   Eig Whole: ln Step frame
-- statement:
--   The Eig Whole construction uses the ln Step frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenAwayAgree.lean#L47-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenAwayAgree.lean#L47-L62

import Mathlib
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_13.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepInlEqInr
import Definitions.hex_ba.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenAwayAgree
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.EigWhole.lnStep_frame {R : Type} [CommRing R] {φ : c.F →+* R} {x : Sp R ⟶ Z.X} (f : EigFrame Z φ x)
    {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] (ψ : R →+* C) (p : ℕ) (hp : p.Prime)
    (hpC : ‖(p : C)‖ < 1) (hpd : ¬ p ∣ (NumberField.discr E).natAbs) (b : Bool) (k : ℕ)
    (z : Letter Dw) (hk : (letters Dw)[k]? = some z) :
    lnStep Z.t (spMap ψ ≫ x) (fun τ i => spMap (dualMap ψ) ≫ f.v τ i) p b (.inr k) =
      lnStep Z.t (spMap ψ ≫ x) (fun τ i => spMap (dualMap ψ) ≫ f.v τ i) p b (.inl (z.1, (z.2 : ℕ))) := by sorry
