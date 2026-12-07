-- Prove2me | Theorems.hex_d7.hex_82.Thm_PositivityTheory_AdelicQuotientData_HeightDropSingle_adelicNorm_drop
-- name    : PositivityTheory.AdelicQuotientData.HeightDropSingle.adelicNorm_drop
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:26:29.11004+00:00
-- url     : https://prove2.me/theorems/d78260c2-da72-5974-981e-281c6a4c9803
-- title:
--   Height Drop Single: adelic Norm drop
-- statement:
--   The Height Drop Single construction uses the adelic Norm drop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/HeightDropSingle.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/HeightDropSingle.lean#L33-L43

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_6b.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightDropSingle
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
open PositivityTheory.AdelicQuotientData.HeightDropSingle
open scoped NumberField.AdeleRing

theorem PositivityTheory.AdelicQuotientData.HeightDropSingle.adelicNorm_drop {K : Type*} [Field K] [NumberField K] {n : ℕ} (p : Fin (n + 1))
    (y : Fin (n + 1) → 𝔸[K]) (hy : y p = 0) :
    adelicNorm y = adelicNorm (fun j => y (p.succAbove j)) := by sorry
