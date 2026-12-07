-- Prove2me | Theorems.hex_c4.hex_6b.Thm_GlobalTheory_KinfCover_rescale_C_eq
-- name    : GlobalTheory.KinfCover.rescale_C_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:16:28.53788+00:00
-- url     : https://prove2.me/theorems/c46b9999-b2ec-5c64-949c-e3b08552917d
-- title:
--   Kinf Cover: rescale C eq
-- statement:
--   The Kinf Cover construction uses the rescale C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMuSemidirectCyclicCoverOfMemGKinfCoeffs.lean#L99-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMuSemidirectCyclicCoverOfMemGKinfCoeffs.lean#L99-L104

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_79.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMuSemidirectCyclicCoverOfMemGKinfCoeffs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.KinfCover
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a]
variable {O : Type} [CommRing O] [Algebra ℤ_[l] O] (t : Wq l a →ₐ[ℤ_[l]] O)
variable {e : ℕ} [NeZero e] (ϖ : PiSys l e)
variable [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
omit [Fact l.Prime]

theorem GlobalTheory.KinfCover.rescale_C_eq {R : Type} [CommRing R] (b r : R) : rescale b (C r) = C r := by sorry
