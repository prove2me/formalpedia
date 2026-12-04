-- Prove2me | Theorems.hex_da.hex_fb.Thm_GlobalTheory_FlagMod_FlagCover_Llam_single_small
-- name    : GlobalTheory.FlagMod.FlagCover.Llam_single_small
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:28:52.802335+00:00
-- url     : https://prove2.me/theorems/dafb9230-f6da-565a-a198-94c8d641d7ac
-- title:
--   Flag Cover: Llam single small
-- statement:
--   The Flag Cover construction uses the Llam single small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/UnitaryWeightExponentVectorSignatureWeightMuZero.lean#L701-L718
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/UnitaryWeightExponentVectorSignatureWeightMuZero.lean#L701-L718

import Mathlib
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfComp
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AllWt (secZ Weight exOf Psi)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
open GlobalTheory.FlagMod.FlagCover
variable (X : FlagCover Y) {S S' : Type} [CommRing S] [Algebra c.F S] [CommRing S'] [Algebra c.F S']
variable {X} {e : Ix Dw → ℤ}
variable (X)
open Classical

theorem GlobalTheory.FlagMod.FlagCover.Llam_single_small (τ : Psi H) (i : Fin (Dw.mult (conjEmb τ.1)))
    (hi : Dw.p + (Dw.q - 1 - i) < Dw.p + Dw.q) :
    X.Llam (Pi.single τ (Pi.single ⟨_, hi⟩ (-1))) = GlobalTheory.CechPic.dual (X.gr (conjEmb τ.1) i) := by sorry
