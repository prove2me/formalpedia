-- Prove2me | Theorems.hex_b4.hex_cb.Thm_GlobalTheory_AlphaPair_DegenDir_cubWeil_one
-- name    : GlobalTheory.AlphaPair.DegenDir.cubWeil_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:14:28.978465+00:00
-- url     : https://prove2.me/theorems/b4cbdb60-db00-5d39-b87f-cd83fef926b8
-- title:
--   Degen Dir: cub Weil one
-- statement:
--   The Degen Dir construction uses the cub Weil one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/NotNondegenerateOfDegenerateSeriesDirection.lean#L134-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/NotNondegenerateOfDegenerateSeriesDirection.lean#L134-L181

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_01.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddPCvOfAddMod
import Definitions.hex_34.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvalPowerSeriesEqOneOfTwoAxesStatement
import Definitions.hex_64.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvPFirstOrderOfEqOne
import Definitions.hex_e3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NotNondegenerateOfDegenerateSeriesDirection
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair GlobalTheory.AlphaPair.DegenDir
variable {S : Scheme.{0}} {Ω : Type} [Field Ω] {s : Sp Ω ⟶ S} {G : Over S} [GrpObj G] {d : ℕ}
  {F : Fin d → PS Ω 2 d} {P : PtFam s G d}

theorem GlobalTheory.AlphaPair.DegenDir.cubWeil_one [IsCommMonObj G] {L : RigLB G} {c : CubicalStr G L} {p : ℕ} [CharP Ω p] {ph1 ph2 : PS Ω 3 d}
    (hF : ∀ j, MvPowerSeries.constantCoeff (F j) = 0)
    (h₁ : ev (n := 2) ![0, pt Ω d 0, pt Ω d 1] ph1 = 1) (h₂ : ev (n := 2) ![pt Ω d 0, 0, pt Ω d 1] ph1 = 1)
    (h₃ : ev (n := 2) ![0, pt Ω d 0, pt Ω d 1] ph2 = 1) (hL : IsPtLaw s G F P) (hU : IsPtUniv s G P)
    (hC : IsPtCube s G c F ph1 ph2 P) {u : Fin d → Ω} {f : PS Ω 1 d}
    (hf : c2 ph2 u = ev (n := 2) ![addOf F (pt Ω d 0) (pt Ω d 1)] f - ev (n := 2) ![pt Ω d 0] f -
      ev (n := 2) ![pt Ω d 1] f)
    {A : Type} [CommRing A] [Algebra Ω A] (π : A →ₐ[Ω] Ω) (hπ : IsNilpotent (RingHom.ker π)) {e : A} (he : e ^ 2 = 0)
    {b : Fin d → A} (hb : ∀ j, IsNilpotent (b j)) (hx : P A (fun j => u j • e) ^ p = 1) (hy : P A b ^ p = 1) :
    CubWeil c p (P A fun j => u j • e) (P A b) 1 := by sorry
