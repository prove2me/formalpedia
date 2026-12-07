-- Prove2me | Theorems.hex_a8.hex_2b.Thm_GlobalTheory_CrysPrism_Compl_isAdicComplete_of
-- name    : GlobalTheory.CrysPrism.Compl.isAdicComplete_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:34.108872+00:00
-- url     : https://prove2.me/theorems/a82b9570-25f4-5892-8d42-609366440eff
-- title:
--   Compl: is Adic Complete of
-- statement:
--   The Compl construction uses the is Adic Complete of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimeNatCastNeZeroWittOfTiltFiniteField.lean#L152-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimeNatCastNeZeroWittOfTiltFiniteField.lean#L152-L154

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
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {O : Type} [CommRing O] [Algebra ℤ_[l] O]
  (t : Wq l a →ₐ[ℤ_[l]] O) (K : Type)
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (e : ℕ)
variable {K}
variable {t e}
variable (t e)

theorem GlobalTheory.CrysPrism.Compl.isAdicComplete_of (hsd : ∀ F ∈ Sd t K e, F ∈ SdSet t K e) :
    IsAdicComplete (Ideal.span {(l : ↥(Sd t K e))}) ↥(Sd t K e) := by sorry
