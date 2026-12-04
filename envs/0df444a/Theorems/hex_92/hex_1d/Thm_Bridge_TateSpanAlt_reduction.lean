-- Prove2me | Theorems.hex_92.hex_1d.Thm_Bridge_TateSpanAlt_reduction
-- name    : Bridge.TateSpanAlt.reduction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:51:58.706519+00:00
-- url     : https://prove2.me/theorems/921de5aa-5d12-5ba6-afa4-54f3441928ce
-- title:
--   Tate Span Alt: reduction
-- statement:
--   The Tate Span Alt construction uses the reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowerSeriesEvaluation.lean#L169-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowerSeriesEvaluation.lean#L169-L182

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.MemLoc
open scoped Formalism.Per
open Bridge Bridge.TateSpanAlt

theorem Bridge.TateSpanAlt.reduction (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (K LL : FinExt l) (s : ℕ) (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR)
    (h1 : GlobalTheory.NL.tS P s ∈ (P.PD K).Fil 1) (h2 : GlobalTheory.NL.tS P s ∉ (P.PD K).Fil 2) :
    ∃ ev : PowerSeries ↥LL.1 →+* P.R.BdR,
      (∀ f (M : ℕ), (ev f - ∑ k ∈ Finset.range M, ι (PowerSeries.coeff k f) * GlobalTheory.NL.tS P s ^ k) ∈
        (P.PD K).Fil M) ∧
      (∀ f (M : ℕ), ev f ∈ (P.PD K).Fil M ↔ (PowerSeries.X : PowerSeries ↥LL.1) ^ M ∣ f) ∧
      IsUnit (GlobalTheory.NL.tS P s) ∧
      (∀ (a : ℤ) (b : P.R.BdR), GlobalTheory.NL.tS P s * b ∈ (P.PD K).Fil (a + 1) ↔ b ∈ (P.PD K).Fil a) ∧
      ∀ b : P.R.BdR, (∀ a, b ∈ (P.PD K).Fil a) → b = 0 := by sorry
