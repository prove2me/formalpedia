-- Prove2me | Theorems.hex_4e.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_pin4
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.pin4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:39:37.423148+00:00
-- url     : https://prove2.me/theorems/4e49a0e6-5c8c-506e-9a88-d2963d3e357c
-- title:
--   Pullback Sections: pin4
-- statement:
--   The Pullback Sections construction uses the pin4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/Pin4.lean#L19-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/Pin4.lean#L19-L49

import Definitions.hex_1c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TorusMatchPf
import Definitions.hex_af.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_Semichar
import Definitions.hex_9f.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_Pin4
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
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
  {U : Unf Xo c σ r} (hU : IsUnf U) {k : U.Comp} {x : (U.X k).dom}
  (W : UnfAt U k x) (A : ReciprocityTheory.ChartRestriction.G.I2.TorusAt (U.X k) x.1)
include hU

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.pin4 (hPP : PPSemicharSt) (Wu : UnitAt W) (hu : ∀ τ' i', ‖dmin (U.X k).Gm x.1 τ' i'‖ = 1)
    (hw : A.w0 = H.w0) (a : (W.F.Di (W.ik k)).La) :
    ((A.T.eps (A.φ ((W.φ k a : (U.X k).Λ) : Fin r → E)) : ℤ) : ℂ) = Wu.χl (W.Pm a) := by sorry
