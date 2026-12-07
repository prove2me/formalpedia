-- Prove2me | Theorems.hex_91.hex_ec.Thm_PositivityTheory_AdelicQuotientData_kernel_equality_first_of
-- name    : PositivityTheory.AdelicQuotientData.kernel_equality_first_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:33:42.354645+00:00
-- url     : https://prove2.me/theorems/91ec824b-3464-5c16-82a2-dbf9afbfd184
-- title:
--   Adelic Quotient Data: kernel equality first of
-- statement:
--   The Adelic Quotient Data construction uses the kernel equality first of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L557-L575
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L557-L575

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_21.hex_db.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_KernelEqualityFirstOf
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

theorem PositivityTheory.AdelicQuotientData.kernel_equality_first_of : jumpWindows.G0 → jumpWindows.G5 → D0 → N0 → P2 → P3 → C0 → RowsInCompactSet → K1 → K7 → K8 → LocalHeckeAlgebra → KU → KEq1 := by sorry
