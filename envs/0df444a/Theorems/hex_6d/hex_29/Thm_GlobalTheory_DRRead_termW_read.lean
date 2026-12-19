-- Prove2me | Theorems.hex_6d.hex_29.Thm_GlobalTheory_DRRead_termW_read
-- name    : GlobalTheory.DRRead.termW_read
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T12:16:23.142885+00:00
-- url     : https://prove2.me/theorems/6d297d96-366f-5afa-993b-bbec4a266bd8
-- title:
--   DRRead: term W read
-- statement:
--   The DRRead construction uses the term W read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticFunctionLineAdeles.lean#L133-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticFunctionLineAdeles.lean#L133-L191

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
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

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
variable {D : D7} (O : Setup D)

theorem GlobalTheory.DRRead.termW_read : ArCalc → ArDegree → ∀ (D : D7) (O : Setup D), O.Core → ∀ R : ℝ, 2 ≤ R → ∀ (c : O.s.Comp) (V : Cover (O.var c)) (x x' : Letter O.S.Dw → HermLB V.p), (∀ z : Letter O.S.Dw, V.Induces (lineAdl O R c (.inl (z.1, z.2)) 1) (x z) 1) → (∀ (k : ℕ) (z : Letter O.S.Dw), (letters O.S.Dw)[k]? = some z → V.Induces (lineAdl O R c (.inr k) 1) (x' z) 1) → ∀ Φ : MvPolynomial (Letter O.S.Dw ⊕ Letter O.S.Dw) ℝ →ₗ[ℝ] ℝ, IsArFun (Sum.elim x x') (O.var c).dim Φ → termW O c R = Φ (pairPol O.S.Dw.mult (dimGr D.what₂.Tau O.N O.j - 1)) / ((∏ σ, ((O.S.Dw.mult σ).factorial : ℝ)) * V.ν) := by sorry
