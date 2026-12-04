-- Prove2me | Theorems.hex_69.hex_62.Thm_GlobalTheory_CompanionTheory_ThTot_ProdMeasPf_rowJ_add
-- name    : GlobalTheory.CompanionTheory.ThTot.ProdMeasPf.rowJ_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:19:41.291992+00:00
-- url     : https://prove2.me/theorems/69622b61-bf33-576a-a611-d68b981b1b02
-- title:
--   Prod Meas Pf: row J add
-- statement:
--   The Prod Meas Pf construction uses the row J add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductMeasureStatement.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductMeasureStatement.lean#L96-L100

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_c6.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductMeasureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure Set
open scoped Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.CompanionTheory.ThTot
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.ProdMeasPf
variable {D : D7} {r s p : ℕ}

theorem GlobalTheory.CompanionTheory.ThTot.ProdMeasPf.rowJ_add (x x' : Mx D r p) (z z' : Mx D s p) : rowJ (x + x') (z + z') = rowJ x z + rowJ x' z' := by sorry
