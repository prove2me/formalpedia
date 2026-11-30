-- Prove2me | Theorems.hex_7f.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_lattice_trace_imaginary_part
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.lattice_trace_imaginary_part
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:08:12.361137+00:00
-- url     : https://prove2.me/theorems/7f97c34a-9b26-579a-a709-871abc3c8a16
-- title:
--   Pullback Sections: lattice trace imaginary part
-- statement:
--   The Pullback Sections construction uses the lattice trace imaginary part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/LatticeTraceImaginaryPart.lean#L156-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/LatticeTraceImaginaryPart.lean#L156-L171

import Definitions.hex_91.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_Pin1
import Definitions.hex_4c.hex_f9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_LatticeTraceImaginaryPart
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
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.I2
open scoped ComplexConjugate
attribute [local instance] Classical.propDecidable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
  {U : Unf Xo c σ r} (hU : IsUnf U) (hσ : GoodEmb c σ) {k : U.Comp} {x : (U.X k).dom}
  (W : UnfAt U k x) (A : ReciprocityTheory.ChartRestriction.G.I2.TorusAt (U.X k) x.1)

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.lattice_trace_imaginary_part (hx : (U.X k).IsOrtho x.1) (Wu : UnitAt W) (a b : (W.F.Di (W.ik k)).La) :
    (Hf (Lmap hU hσ W A (star (W.Pm a))) (Lmap hU hσ W A (star (W.Pm b)))).im =
        A.sg * ((Algebra.trace ℚ E ((U.X k).ξ0 * herm (U.X k).Gm ((W.φ k a : (U.X k).Λ) : Fin r → E)
          ((W.φ k b : (U.X k).Λ) : Fin r → E)) : ℚ) : ℝ) ∧
      (star (hermForm Wu.Hm (star (star (W.Pm a))) (star (star (W.Pm b))))).im =
        ((Algebra.trace ℚ E ((U.X k).ξ0 * herm (U.X k).Gm ((W.φ k a : (U.X k).Λ) : Fin r → E)
          ((W.φ k b : (U.X k).Λ) : Fin r → E)) : ℚ) : ℝ) := by sorry
