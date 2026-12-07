-- Prove2me | Theorems.hex_95.hex_53.Thm_PositivityTheory_AdelicQuotientData_PsiDeterminantFlag_dt_fl
-- name    : PositivityTheory.AdelicQuotientData.PsiDeterminantFlag.dt_fl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:31:54.493069+00:00
-- url     : https://prove2.me/theorems/955316e0-c7f6-58f2-9e1c-0d99846862c9
-- title:
--   Psi Determinant Flag: dt fl
-- statement:
--   The Psi Determinant Flag construction uses the dt fl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PsiDeterminantFlag.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PsiDeterminantFlag.lean#L24-L40

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_07.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUnipBOfMemUnipotent
import Definitions.hex_48.hex_d9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PsiDeterminantFlag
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
open PositivityTheory.AdelicQuotientData.PsiDeterminantFlag
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.PsiDeterminantFlag.dt_fl (hG0 : jumpWindows.G0) (hD0 : D0) (w : Pl E)
    (n : GL (Fin k) (w.adicCompletion E)) (hn : n ∈ Iwasawa.unipotent (w.adicCompletion E) k)
    (κ : GL (Fin k) (w.adicCompletion E)) (hκ : κ ∈ GLnLocal.integralGL (w.adicCompletion E) k)
    (l : Fin k → ℤ) :
    Dt (fl k w (n * Iwasawa.torusPow (w.adicCompletion E) k l * κ)) =
      (Ideal.absNorm w.asIdeal : ℝ) ^ (-∑ i, l i) := by sorry
