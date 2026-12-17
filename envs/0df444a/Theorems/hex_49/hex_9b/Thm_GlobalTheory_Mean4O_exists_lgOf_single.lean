-- Prove2me | Theorems.hex_49.hex_9b.Thm_GlobalTheory_Mean4O_exists_lgOf_single
-- name    : GlobalTheory.Mean4O.exists_lgOf_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:44:37.897773+00:00
-- url     : https://prove2.me/theorems/499b10b8-e7f1-5ec7-a16b-85a4e0e7e607
-- title:
--   Mean4 O: exists lg Of single
-- statement:
--   The Mean4 O construction uses the exists lg Of single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootMetricFinitelyManyPlaces.lean#L46-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootMetricFinitelyManyPlaces.lean#L46-L63

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_e8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WLeOneOfIsIntegral
import Definitions.hex_b8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootMetricFinitelyManyPlaces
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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : Model Xo c β}
  {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)

theorem GlobalTheory.Mean4O.exists_lgOf_single (a : Sym E) (y : AlgPt Y.Y) :
    ∃ (G : ℤ → AlgebraicClosure F) (L : ∀ v : HeightOneSpectrum (𝓞 F), TrueGeo.Ext v → ℝ),
      (letterOf Dw a.2.2 = none → ∀ v ε, L v ε = 0) ∧
      ∀ v ε, (∀ n, lgOf Y (Finsupp.single a n) v ε y = 0) ∨
        ∀ n : ℤ, lgOf Y (Finsupp.single a n) v ε y = Real.log (ε.w (G n)) + n * L v ε := by sorry
