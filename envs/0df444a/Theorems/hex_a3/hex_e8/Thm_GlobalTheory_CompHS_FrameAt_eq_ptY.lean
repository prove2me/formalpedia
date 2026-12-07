-- Prove2me | Theorems.hex_a3.hex_e8.Thm_GlobalTheory_CompHS_FrameAt_eq_ptY
-- name    : GlobalTheory.CompHS.FrameAt.eq_ptY
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:50.50294+00:00
-- url     : https://prove2.me/theorems/a3e829f3-3466-567c-af99-5a5fe2ad7095
-- title:
--   Frame At: eq pt Y
-- statement:
--   The Frame At construction uses the eq pt Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsHomWeightHomWeight.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsHomWeightHomWeight.lean#L31-L33

import Mathlib
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Definitions.hex_f5.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomWeightHomWeight
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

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
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CxPts
open GlobalTheory.AllWt (secZ exOf wtOf lieFacZ modelWt homN)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag kap)
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)} {r : ℕ}
variable (X : FlagCover Y) {σ : c.F →+* ℂ} (U : Unf Xo c σ r) (x : ℝ)
variable {X U} {z : Sp (CAt σ) ⟶ X.YY} {j j' : X.F.J} {k k' : U.Comp} {w : (U.X k).dom} {w' : (U.X k').dom}
  {t t' : Ix Dw → (CAt σ)ˣ}

theorem GlobalTheory.CompHS.FrameAt.eq_ptY (h : FrameAt X U z j k w t) : z = X.ptY (U.un k w) := by sorry
