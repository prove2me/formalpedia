-- Prove2me | Theorems.hex_75.hex_00.Thm_GlobalTheory_FrameCompare_hasUnits_iff_clauses
-- name    : GlobalTheory.FrameCompare.hasUnits_iff_clauses
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:33:41.452882+00:00
-- url     : https://prove2.me/theorems/7500aed8-65a5-5006-a13b-4818594e2cfc
-- title:
--   Frame Compare: has Units iff clauses
-- statement:
--   The Frame Compare construction uses the has Units iff clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/SecondCubicalLawIffClause.lean#L377-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/SecondCubicalLawIffClause.lean#L377-L386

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

theorem GlobalTheory.FrameCompare.hasUnits_iff_clauses (F : Fin d → PS S 2 d) (A : 𝓞 E → Pt S 1 d) (ph1 ph2 : PS S 3 d) (sy : PS S 2 d)
    (ad : 𝓞 E → PS S 2 d) : HasUnits t x0 e F A ph1 ph2 sy ad ↔
      IsFrameG t x0 d (ptsOf t x0 j) F A ph1 ph2 sy ad (frEquiv t x0 j e) ∧
      FrTrunc t x0 d (ptsOf t x0 j) (frEquiv t x0 j e) ∧ FrAxes t x0 d (ptsOf t x0 j) (frEquiv t x0 j e) ∧
      ∀ a, ∃ wL : AdTy t a, (wL.IsGen ∧ AdRigid t a wL) ∧
        AdClause t x0 d (ptsOf t x0 j) (frEquiv t x0 j e) A a wL (ad a) := by sorry
