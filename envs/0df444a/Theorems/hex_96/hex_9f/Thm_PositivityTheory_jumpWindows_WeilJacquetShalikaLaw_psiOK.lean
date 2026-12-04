-- Prove2me | Theorems.hex_96.hex_9f.Thm_PositivityTheory_jumpWindows_WeilJacquetShalikaLaw_psiOK
-- name    : PositivityTheory.jumpWindows.WeilJacquetShalikaLaw.psiOK
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:52:10.661703+00:00
-- url     : https://prove2.me/theorems/969f3664-bffc-591f-908d-e3803e48dd82
-- title:
--   Weil Jacquet Shalika Law: psi OK
-- statement:
--   The Weil Jacquet Shalika Law construction uses the psi OK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/WeilJacquetShalikaLaw.lean#L68-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/WeilJacquetShalikaLaw.lean#L68-L79

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_0d.hex_5b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_SatakeEigenvalues
import Definitions.hex_be.hex_0b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WeilJacquetShalikaLaw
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
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.WeilJacquetShalikaLaw
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem PositivityTheory.jumpWindows.WeilJacquetShalikaLaw.psiOK {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ) {w : Pl E} (hc : Cond ψ w) :
    PositivityTheory.JacquetShalikaLocal.PsiOK (psiW ψ w) := by sorry
