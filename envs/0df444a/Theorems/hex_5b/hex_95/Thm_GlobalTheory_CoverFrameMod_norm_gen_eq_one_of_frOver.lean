-- Prove2me | Theorems.hex_5b.hex_95.Thm_GlobalTheory_CoverFrameMod_norm_gen_eq_one_of_frOver
-- name    : GlobalTheory.CoverFrameMod.norm_gen_eq_one_of_frOver
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:25:26.458604+00:00
-- url     : https://prove2.me/theorems/5b950c23-f680-5d61-b4a4-b6b8776cd4e1
-- title:
--   Cover Frame Mod: norm gen eq one of fr Over
-- statement:
--   The Cover Frame Mod construction uses the norm gen eq one of fr Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormGenEqOneOfFrOver.lean#L210-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormGenEqOneOfFrOver.lean#L210-L355

import Mathlib
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CabsGenEqOneOfNormPin
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_25.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormGenEqOneOfFrOver
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverFrameMod
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GeoLevel GlobalTheory.LevelCusp GlobalTheory.FrameUnif
open scoped Matrix
open GlobalTheory.UnitFrameGen MeasureTheory
set_option maxHeartbeats 1600000

theorem GlobalTheory.CoverFrameMod.norm_gen_eq_one_of_frOver {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l}
    {c : Coeff l} {n : ℕ} (d : DeltaDat Xo c n) {σ : c.F →+* ℂ} {σ₂ : d.c₂.F →+* ℂ} {σ' : KA l →+* ℂ}
    {σ₂' : KA d.l₂ →+* ℂ} {g : ℕ} {ty ty₂ : Fin g → (E →+* ℂ)} (F₂ : FamilyUnif d.Xo₂ σ₂' ty₂)
    (F : FamilyUnif Xo σ' ty) (i : Fin F₂.n) (i' : Fin F.n) (P : (F₂.Di i).La →+ (Fin g → ℂ))
    (P' : (F.Di i').La →+ (Fin g → ℂ)) (y₀ : FrPt d.Xo₂ d.c₂ (CAt σ₂)) (z₀ y' : FrPt Xo c (CAt σ))
    (t : Ix Dw → (CAt σ)ˣ) (hp : IsPeriod (F₂.Di i) ty₂ P) (hp' : IsPeriod (F.Di i') ty P')
    (hu : y₀.x = F₂.u i P) (hu' : z₀.x = F.u i' P') (hx : NormPin F₂ i P y₀) (hx' : NormPin F i' P' z₀)
    (hmv : @FrOver E _ _ _ H Dw l Xo c n d (CAt σ) _ _ (RingHom.toAlgebra (R := d.c₂.F) (S := CAt σ) σ₂) y₀ y')
    (hb : FrBor t z₀ y') : ‖toC (t none : CAt σ)‖ = 1 := by sorry
