-- Prove2me | Theorems.hex_9a.hex_0a.Thm_PositivityTheory_AdelicQuotientData_RowsCompactSum_contFin
-- name    : PositivityTheory.AdelicQuotientData.RowsCompactSum.contFin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:04:35.65056+00:00
-- url     : https://prove2.me/theorems/9a0a56c2-d9c5-589c-8545-361921976bff
-- title:
--   Rows Compact Sum: cont Fin
-- statement:
--   The Rows Compact Sum construction uses the cont Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/RowsCompactSum.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/RowsCompactSum.lean#L19-L20

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_af.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicGLHomeomorphInfiniteFinite
import Definitions.hex_18.hex_e0.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_RowsCompactSum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.RowsCompactSum
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.RowsCompactSum.contFin : Continuous (fun (y : Fin k → Ad E) (i : Fin k) => pFin E (y i)) := by sorry
