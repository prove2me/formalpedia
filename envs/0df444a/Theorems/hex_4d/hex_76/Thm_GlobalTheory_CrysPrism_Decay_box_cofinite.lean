-- Prove2me | Theorems.hex_4d.hex_76.Thm_GlobalTheory_CrysPrism_Decay_box_cofinite
-- name    : GlobalTheory.CrysPrism.Decay.box_cofinite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:28:23.203383+00:00
-- url     : https://prove2.me/theorems/4d767f4b-f713-5c4c-bcbf-e6bf58b855e5
-- title:
--   Decay: box cofinite
-- statement:
--   The Decay construction uses the box cofinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusPreservesLadicDecayDividedPower.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusPreservesLadicDecayDividedPower.lean#L55-L60

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_26.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPreservesLadicDecayDividedPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism GlobalTheory.CrysPrism.Decay
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {O : Type} [CommRing O] [Algebra ℤ_[l] O]
  (t : Wq l a →ₐ[ℤ_[l]] O) (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  (e : ℕ)

theorem GlobalTheory.CrysPrism.Decay.box_cofinite (M : ℕ) : ∀ᶠ p : ℕ × ℕ in cofinite, M < p.1 ∨ M < p.2 := by sorry
