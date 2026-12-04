-- Prove2me | Theorems.hex_7d.hex_75.Thm_GlobalTheory_PMon_no_fil_zero_neg_slope
-- name    : GlobalTheory.PMon.no_fil_zero_neg_slope
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:28:43.216352+00:00
-- url     : https://prove2.me/theorems/7d75c810-9087-5659-8843-18da0f7af8f7
-- title:
--   PMon: no fil zero neg slope
-- statement:
--   The PMon construction uses the no fil zero neg slope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfFrobeniusPeriodicMemDeRhamFilZero.lean#L23-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfFrobeniusPeriodicMemDeRhamFilZero.lean#L23-L116

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_cf.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfFrobeniusPeriodicMemDeRhamFilZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon

theorem GlobalTheory.PMon.no_fil_zero_neg_slope : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (h d : ℕ), 0 < h → 0 < d → ∀ c : P.R.B, (l : P.R.B) ^ d * P.φB^[h] c = c →
    (∀ j < h, ev P j c ∈ Fil P 0) → c = 0 := by sorry
