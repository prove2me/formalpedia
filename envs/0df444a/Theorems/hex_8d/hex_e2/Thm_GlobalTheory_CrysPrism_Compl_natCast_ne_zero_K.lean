-- Prove2me | Theorems.hex_8d.hex_e2.Thm_GlobalTheory_CrysPrism_Compl_natCast_ne_zero_K
-- name    : GlobalTheory.CrysPrism.Compl.natCast_ne_zero_K
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:22.6295+00:00
-- url     : https://prove2.me/theorems/8de208bd-e7a6-5e4b-bf35-34e7a0f4456e
-- title:
--   Compl: nat Cast ne zero K
-- statement:
--   The Compl construction uses the nat Cast ne zero K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimeNatCastNeZeroWittOfTiltFiniteField.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimeNatCastNeZeroWittOfTiltFiniteField.lean#L17-L20

import Mathlib
import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_19.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimeNatCastNeZeroWittOfTiltFiniteField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter
  GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism GlobalTheory.CrysPrism.Compl

theorem GlobalTheory.CrysPrism.Compl.natCast_ne_zero_K (l : ℕ) [Fact l.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[l] K] {n : ℕ}
    (hn : n ≠ 0) : (n : K) ≠ 0 := by sorry
