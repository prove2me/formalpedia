-- Prove2me | Theorems.hex_7e.hex_a0.Thm_GlobalTheory_FrameCompare_formEq_pad
-- name    : GlobalTheory.FrameCompare.formEq_pad
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:34:01.566559+00:00
-- url     : https://prove2.me/theorems/7ea0522e-89ac-5912-b29c-85608916b4ef
-- title:
--   Frame Compare: form Eq pad
-- statement:
--   The Frame Compare construction uses the form Eq pad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/SecondCubicalLawIffClause.lean#L388-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/SecondCubicalLawIffClause.lean#L388-L395

import Mathlib
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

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
open GlobalTheory GlobalTheory.FrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
open MvPolynomial (X)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) {d : ℕ}

variable {t x0} {j : JetPts t.G x0 d} (e : FrameFam t.G x0 t.PP.L j)

theorem GlobalTheory.FrameCompare.formEq_pad {X Y : Scheme.{0}} {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (ε : K → ℤ) (g₁ g₂ g₃ : Y ⟶ Y)
    (h₁ : ∀ (U : Type) [CommGroup U] (h : (Y ⟶ X) → U), ∏ i, h (g₁ ≫ φ i) ^ ε i = 1)
    (h₂ : ∀ (U : Type) [CommGroup U] (h : (Y ⟶ X) → U), ∏ i, h (g₂ ≫ φ i) ^ ε i = 1)
    (h₃ : ∀ (U : Type) [CommGroup U] (h : (Y ⟶ X) → U), ∏ i, h (g₃ ≫ φ i) ^ ε i = 1) :
    FormEq (Sum.elim φ (Sum.elim (fun k => g₁ ≫ φ k) (Sum.elim (fun k => g₂ ≫ φ k) (fun k => g₃ ≫ φ k))))
      (Sum.elim ε (Sum.elim (fun k => -ε k) (Sum.elim (fun k => -ε k) ε))) φ ε := by sorry
