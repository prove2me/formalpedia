-- Prove2me | Theorems.hex_ae.hex_8b.Thm_GlobalTheory_ArLieBase_sum_smul_chain
-- name    : GlobalTheory.ArLieBase.sum_smul_chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:56:54.264298+00:00
-- url     : https://prove2.me/theorems/ae8bdd35-6449-597f-8234-439ee05bd4eb
-- title:
--   Ar Lie Base: sum smul chain
-- statement:
--   The Ar Lie Base construction uses the sum smul chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticModelFlagHeightSecond.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticModelFlagHeightSecond.lean#L56-L61

import Mathlib
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagHeightSecond
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArLieBase

theorem GlobalTheory.ArLieBase.sum_smul_chain {K M : Type} [CommRing K] [AddCommMonoid M] [Module K M] {r : ℕ} {u v : Fin r → M} {w : M}
    (A : Matrix (Fin r) (Fin r) K) (b : Fin r → K) (h1 : ∀ i, v i = ∑ a, A a i • u a) (h2 : w = ∑ i, b i • v i) :
    w = ∑ a, (∑ i, A a i * b i) • u a := by sorry
