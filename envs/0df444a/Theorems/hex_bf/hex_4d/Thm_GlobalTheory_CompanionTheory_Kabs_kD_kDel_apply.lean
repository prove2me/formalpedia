-- Prove2me | Theorems.hex_bf.hex_4d.Thm_GlobalTheory_CompanionTheory_Kabs_kD_kDel_apply
-- name    : GlobalTheory.CompanionTheory.Kabs.kD_kDel_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T11:51:14.533359+00:00
-- url     : https://prove2.me/theorems/bf4d15e9-445e-41e1-a204-f98af89d0616
-- title:
--   Kabs: k D k Del apply
-- statement:
--   The Kabs construction uses the k D k Del apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KDKDelApply.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KDKDelApply.lean#L8-L17

import Mathlib
import Definitions.hex_b9.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaAbsoluteValues_KSumApply
import Definitions.hex_37.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KDKDelApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Cz Fin Function
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Kabs

theorem GlobalTheory.CompanionTheory.Kabs.kD_kDel_apply {P : Type} [AddCommGroup P] [Module ℝ P] {M : Type} [AddCommGroup M]
    [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] {β : Type} [Fintype β]
    (T T' : P →ₗ[ℝ] Module.End ℂ M) (b : β → P) {n : ℕ}
    (θ : P [⋀^Fin (n + 1)]→ₗ[ℝ] M) (Y : Fin (n + 1) → P) :
    kD T (kDel T' b θ) Y = ∑ s, ∑ i, T (Y s) (T' (b i) (θ (Function.update Y s (b i)))) := by sorry
