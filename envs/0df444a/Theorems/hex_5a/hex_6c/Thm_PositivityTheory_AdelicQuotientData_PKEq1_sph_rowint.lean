-- Prove2me | Theorems.hex_5a.hex_6c.Thm_PositivityTheory_AdelicQuotientData_PKEq1_sph_rowint
-- name    : PositivityTheory.AdelicQuotientData.PKEq1.sph_rowint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:07.30111+00:00
-- url     : https://prove2.me/theorems/5a6cfe00-6a6b-53b6-843e-b8c8fb2d7cc2
-- title:
--   PKEq1: sph rowint
-- statement:
--   The PKEq1 construction uses the sph rowint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L442-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L442-L445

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
open PositivityTheory.AdelicQuotientData.PKEq1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
open scoped ValuativeRel
open scoped ValuativeRel

theorem PositivityTheory.AdelicQuotientData.PKEq1.sph_rowint {w : Pl E} (r : Fin k → w.adicCompletion E) (hr : ∀ c, r c ∈ 𝒪[w.adicCompletion E])
    (M : Matrix (Fin k) (Fin k) (w.adicCompletion E)) (hM : ∀ i j, M i j ∈ 𝒪[w.adicCompletion E]) (c : Fin k) :
    (∑ j, r j * M j c) ∈ 𝒪[w.adicCompletion E] := by sorry
