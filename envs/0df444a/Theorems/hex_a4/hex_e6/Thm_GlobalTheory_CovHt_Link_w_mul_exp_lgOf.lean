-- Prove2me | Theorems.hex_a4.hex_e6.Thm_GlobalTheory_CovHt_Link_w_mul_exp_lgOf
-- name    : GlobalTheory.CovHt.Link.w_mul_exp_lgOf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T22:55:53.601701+00:00
-- url     : https://prove2.me/theorems/a4e6bd0a-50ce-5c05-9329-f654ff4312ea
-- title:
--   Link: w mul exp lg Of
-- statement:
--   The Link construction uses the w mul exp lg Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormEqDrViaPower.lean#L101-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormEqDrViaPower.lean#L101-L113

import Mathlib
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrViaNonneg
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_2b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LgOfSingleNegOneEqNeg
import Definitions.hex_b8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormEqDrViaPower
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link
open Formalism.L2.Geo GlobalTheory.Toroidal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)

theorem GlobalTheory.CovHt.Link.w_mul_exp_lgOf (w : Sym E →₀ ℤ) (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F))
    (hv : (p : 𝓞 F) ∈ v.asIdeal) (ε : Ext v) (y : AlgPt Y.Y) {f : Y.Y.Fn} (hf : f ∈ Y.Y.H0 (divOf Y (expo Dw w))) :
    ε.w (valAt y.1 (f * (eqn (divOf Y (expo Dw w)) (below y.1) : Y.Y.Fn))) * Real.exp (lgOf Y w v ε y) =
      (‖ioOf p ε (valAt y.1 (f * ((∏ z : Letter Dw,
        ((Y.gr_spec (below y.1)).choose_spec.choose_spec.choose z.1 z.2) ^ expo Dw w z : Y.Y.Fnˣ) : Y.Y.Fn)))‖ *
        Real.exp (stepSumVia Y w p y.1 (ioOf p ε))) ^ (-Real.log (ε.w (p : AlgebraicClosure F)) / Real.log p) := by sorry
