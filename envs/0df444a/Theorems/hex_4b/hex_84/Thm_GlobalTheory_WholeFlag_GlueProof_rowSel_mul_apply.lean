-- Prove2me | Theorems.hex_4b.hex_84.Thm_GlobalTheory_WholeFlag_GlueProof_rowSel_mul_apply
-- name    : GlobalTheory.WholeFlag.GlueProof.rowSel_mul_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:00:12.427318+00:00
-- url     : https://prove2.me/theorems/4b84ab71-f414-5a82-ae55-29de29399b4b
-- title:
--   Glue Proof: row Sel mul apply
-- statement:
--   The Glue Proof construction uses the row Sel mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeChartHeightBound.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeChartHeightBound.lean#L34-L36

import Mathlib
import Definitions.hex_65.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtMulTriangular
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartLineBaseRegularStatement
import Definitions.hex_13.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartMinorRegularityStatement
import Definitions.hex_7b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartSectionDivisorStatement
import Definitions.hex_ff.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameDetIsUnitOfIsotropicStatement
import Definitions.hex_84.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CramerTriBlockTriangular
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZeroAtOfWLtOne
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameLeftInvMap
import Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameGram
import Definitions.hex_20.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartHeightBound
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
open scoped Classical
open MvPolynomial Formalism.BasicNotions.DV
open GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag
open GlobalTheory.Cartier GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.WholeFlag
open IsDedekindDomain GlobalTheory.WholeFlag.Glue GlobalTheory.WholeFlag.GlueProof
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.GlueProof

theorem GlobalTheory.WholeFlag.GlueProof.rowSel_mul_apply {R : Type} [CommRing R] {g : ℕ} {n : Type} [Fintype n] (τ : Fin g → Fin (g + g))
    (M : Matrix (Fin (g + g)) n R) (l : Fin g) (k : n) : (rowSel (R := R) τ * M : Matrix (Fin g) n R) l k = M (τ l) k := by sorry
