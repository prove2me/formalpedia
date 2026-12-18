-- Prove2me | Theorems.hex_a4.hex_15.Thm_GlobalTheory_DRRead_rootDiscr_eq_vdm
-- name    : GlobalTheory.DRRead.rootDiscr_eq_vdm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T12:11:03.836989+00:00
-- url     : https://prove2.me/theorems/a415a292-163d-5794-aa53-75cb443bd83d
-- title:
--   DRRead: root Discr eq vdm
-- statement:
--   The DRRead construction uses the root Discr eq vdm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticFunctionLineAdeles.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticFunctionLineAdeles.lean#L25-L29

import Mathlib
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedRankOne
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_83.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnRegularFlagged
import Definitions.hex_79.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousSides
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSectionLiftsMetric
import Definitions.hex_68.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLineBundleInducedArith
import Definitions.hex_4d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverInducesDualLineBundle
import Definitions.hex_84.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFamilySignsDimensionCount
import Definitions.hex_1d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFamilyRelabelledSigns
import Definitions.hex_7c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormRelabelling
import Definitions.hex_68.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionVandermondeClass
import Definitions.hex_72.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionLineAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.MixDens GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Published
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DRRead

theorem GlobalTheory.DRRead.rootDiscr_eq_vdm {ι : Type} [Fintype ι] (m : ι → ℕ) : GlobalTheory.GoodMetric.rootDiscr m = MixDens.vdm m := by sorry
