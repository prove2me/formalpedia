-- Prove2me | Theorems.hex_76.hex_ec.Thm_GlobalTheory_FlagCls_MatGr_card_le_of_rows
-- name    : GlobalTheory.FlagCls.MatGr.card_le_of_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:17:07.334486+00:00
-- url     : https://prove2.me/theorems/76ecbdea-622b-544d-bf70-3a42b3a8605c
-- title:
--   Mat Gr: card le of rows
-- statement:
--   The Mat Gr construction uses the card le of rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagMatrixGradedQuotient.lean#L39-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagMatrixGradedQuotient.lean#L39-L53

import Mathlib
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_16.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixGradedQuotient
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.FlagCls GlobalTheory.FlagCls.MatGr
open Limits

theorem GlobalTheory.FlagCls.MatGr.card_le_of_rows {K : Type} [Field K] {r n : ℕ} (hn : n ≤ r) (A : Matrix (Fin r) (Fin r) K)
    {κ : Type} [Fintype κ] (v : κ → Fin r → K) (hv : LinearIndependent K v)
    (h : ∀ k, ∃ cf : Fin r → K, (∀ l : Fin r, n ≤ l → cf l = 0) ∧ v k = Matrix.vecMul cf A) :
    Fintype.card κ ≤ n := by sorry
