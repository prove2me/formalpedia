-- Prove2me | Theorems.hex_77.hex_da.Thm_GlobalTheory_FrameCompare_val_castGen
-- name    : GlobalTheory.FrameCompare.val_castGen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:35:49.550551+00:00
-- url     : https://prove2.me/theorems/77da68a8-c19e-5a7f-997b-f42de687496d
-- title:
--   Frame Compare: val cast Gen
-- statement:
--   The Frame Compare construction uses the val cast Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/SecondCubicalLawIffClause.lean#L179-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/SecondCubicalLawIffClause.lean#L179-L182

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
attribute [local semireducible] castGen

theorem GlobalTheory.FrameCompare.val_castGen {T : Over X0} {p q : Fin 2 → (T ⟶ t.G)} (h : p = q) (g : LB.Gen (cubeLB t.G p t.PP.L))
    {Z : Scheme.{0}} (r : Z ⟶ T.left) (z : Z) (J : (Z ⟶ t.G.left) → t.PP.L.ι) :
    val (L := t.PP.L) (φ := cφG t q) (ε := cε 2) (castGen t h g) r z J =
      val (L := t.PP.L) (φ := lamφ t.G p) (ε := lamε) g r z J := by sorry
