-- Prove2me | Theorems.hex_b2.hex_d7.Thm_GlobalTheory_LocM_MapComp_isTrans_comp
-- name    : GlobalTheory.LocM.MapComp.isTrans_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:25:42.409477+00:00
-- url     : https://prove2.me/theorems/b2d74bb0-550a-5596-bd60-51b1d67e03a0
-- title:
--   Map Comp: is Trans comp
-- statement:
--   The Map Comp construction uses the is Trans comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingHomExtValuationSubring.lean#L221-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingHomExtValuationSubring.lean#L221-L261

import Mathlib
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingHomExtValuationSubring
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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LieLocBasis GlobalTheory.ShFam.EigLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (IsUnivChart sp)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.MapComp
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.LocM.MapComp.isTrans_comp {i i₁ i₂ : Idx H p} {τ₁ : (Y i₁).X ⟶ (Y i).X} {τ₂ : (Y i₂).X ⟶ (Y i₁).X}
    {mu₁ : SABMap (Y i₁).t (Y i).t τ₁} {mu₂ : SABMap (Y i₂).t (Y i₁).t τ₂} (d₁ : i.l.Dvd i₁.l) (d₂ : i₁.l.Dvd i₂.l)
    (h₁ : IsTrans i i₁ τ₁ mu₁) (h₂ : IsTrans i₁ i₂ τ₂ mu₂) (mu : SABMap (Y i₂).t (Y i).t (τ₂ ≫ τ₁))
    (hmu : mu.φ = mu₂.φ ≫ mu₁.φ) : IsTrans i i₂ (τ₂ ≫ τ₁) mu := by sorry
