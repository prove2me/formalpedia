-- Prove2me | Theorems.hex_a6.hex_eb.Thm_GlobalTheory_CrysPrism_Compl_prime_natCast_ne_zero_wittOfTiltFiniteField
-- name    : GlobalTheory.CrysPrism.Compl.prime_natCast_ne_zero_wittOfTiltFiniteField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:18:28.900397+00:00
-- url     : https://prove2.me/theorems/a6eb0872-67cd-5696-a3c2-5e67bb091c2c
-- title:
--   Compl: prime nat Cast ne zero witt Of Tilt Finite Field
-- statement:
--   The Compl construction uses the prime nat Cast ne zero witt Of Tilt Finite Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimeNatCastNeZeroWittOfTiltFiniteField.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimeNatCastNeZeroWittOfTiltFiniteField.lean#L41-L44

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
include t K

theorem GlobalTheory.CrysPrism.Compl.prime_natCast_ne_zero_wittOfTiltFiniteField : (l : Wq l a) ≠ 0 := by sorry
