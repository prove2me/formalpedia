-- Prove2me | Theorems.hex_bf.hex_6a.Thm_GlobalTheory_CompanionTheory_MirLevi_ker_abs
-- name    : GlobalTheory.CompanionTheory.MirLevi.ker_abs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:39:02.544891+00:00
-- url     : https://prove2.me/theorems/bf6a31fa-49f1-57fa-b5c9-f161007d7a65
-- title:
--   Mir Levi: ker abs
-- statement:
--   The Mir Levi construction uses the ker abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiPgRankZeroHolds.lean#L166-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiPgRankZeroHolds.lean#L166-L207

import Mathlib
import Definitions.hex_3a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MvecLeviMulUv
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_bf.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuous
import Definitions.hex_29.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedBallIndicatorStatement
import Definitions.hex_f7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantFiniteBallSumStatement
import Definitions.hex_e7.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionBallIndicatorSpanStatement
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_a3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirLevi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]

theorem GlobalTheory.CompanionTheory.MirLevi.ker_abs {X E A : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup E] [Module ℂ E] [AddCommGroup A]
    (T : X →ₗ[ℂ] E) (r : X →ₗ[ℂ] A → E) (hinj : Function.Injective r) (tr : A → X →ₗ[ℂ] X)
    (hr : ∀ a f v, r (tr a f) v = r f (v + a)) (χ : A → ℂ)
    (hT1 : ∀ a f, T (tr a f) = χ a • T f) (L : A → Prop) [DecidablePred L] (c : ℂ) (hc : c ≠ 0) (b : E → X)
    (hb : ∀ e v, r (b e) v = if L v then e else 0) (hTb : ∀ e, T (b e) = c • e)
    (K : Submodule ℂ X) (key : ∀ x g, tr (-x) g - χ (-x) • g ∈ K) (f : X) (hf : T f = 0) (R : Finset A)
    (hR : ∀ v, r f v = ∑ x ∈ R, if L (v - x) then r f x else 0) : f ∈ K := by sorry
