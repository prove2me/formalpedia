-- Prove2me | Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FlagCls_Lift_exists_coord
-- name    : GlobalTheory.FlagCls.Lift.exists_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:23:37.830915+00:00
-- url     : https://prove2.me/theorems/5a9ebf23-5df2-5d33-9931-72ae414bac6d
-- title:
--   Lift: exists coord
-- statement:
--   The Lift construction uses the exists coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalFlagFamilyHeight.lean#L29-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalFlagFamilyHeight.lean#L29-L45

import Mathlib
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagHeightSecond
import Definitions.hex_bb.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagOfInvertibleMatrixStatement
import Definitions.hex_ac.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixStepIsomorphismStatement
import Definitions.hex_04.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixTransportFibreStatement
import Definitions.hex_e8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagBundleRankDualStatement
import Definitions.hex_d7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagFamilyHeight
import Theorems.hex_f1.hex_66.Thm_GlobalTheory_CM_exists_coord
import Theorems.hex_19.hex_27.Thm_GlobalTheory_DatumCoord_exists_coord
import Theorems.hex_c4.hex_40.Thm_GlobalTheory_EllipticHom_exists_coord
import Theorems.hex_f2.hex_91.Thm_GlobalTheory_EquivDesc_exists_coord
import Theorems.hex_09.hex_f1.Thm_GlobalTheory_Ex_StepInh_exists_coord
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_NormGlue_exists_coord
import Theorems.hex_42.hex_e1.Thm_GlobalTheory_OneBasis_UnitTerm_exists_coord
import Theorems.hex_53.hex_5a.Thm_GlobalTheory_PELPeriod_exists_coord
import Theorems.hex_04.hex_bc.Thm_GlobalTheory_SectionsDescent_exists_coord
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_SelfDualGenus_exists_coord
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_49.hex_ce.Thm_GlobalTheory_ZJ_Core_exists_coord
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open GlobalTheory.FlagCls
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCls GlobalTheory.FlagCls.Lift

theorem GlobalTheory.FlagCls.Lift.exists_coord {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
    {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} {Oz : Type} [CommRing Oz]
    {β : Oz →+* c.F} (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) {K : Type} [CommRing K] {χ : c.F →+* K}
    {x : Sp K ⟶ Z.X} (g : EigFrame Z χ x) {τ : E →+* ℂ} {r : ℕ} (hr : r = Dw.mult τ)
    {u : Fin r → (Sp (DualNumber K) ⟶ Z.t.G.left)} (hu : ArLieBase.IsEigBasis Z χ x τ u) :
    ∃ d : Matrix (Fin r) (Fin r) K, IsUnit d.det ∧ ∀ i, IsCombAtG Z.t x u (d i) (g.v τ (Fin.cast hr i)) := by sorry
