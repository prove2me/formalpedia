-- Prove2me | Theorems.hex_a2.hex_37.Thm_GlobalTheory_LcSemisimple_chain_aeval_mem
-- name    : GlobalTheory.LcSemisimple.chain_aeval_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:48:16.539122+00:00
-- url     : https://prove2.me/theorems/a2377f66-a78a-5c04-b7bf-1ec297df7c93
-- title:
--   Lc Semisimple: chain aeval mem
-- statement:
--   The Lc Semisimple construction uses the chain aeval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameDescentConnectionSemisimpleEigenvalues.lean#L10-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameDescentConnectionSemisimpleEigenvalues.lean#L10-L60

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGradedStatement
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAddStatement
import Definitions.hex_42.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentConnectionSemisimpleEigenvalues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.LcSemisimple

theorem GlobalTheory.LcSemisimple.chain_aeval_mem : ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] (T : Module.End K V) (F : ℤ → Submodule K V) (lam : ℤ → K) (W W' : Submodule K V) (a b : ℤ) (J : Finset ℤ), a ≤ b → (∀ j, ∀ x ∈ F j, T x - lam j • x ∈ F (j + 1)) → (∀ x ∈ W, T x ∈ W) → (∀ x ∈ W', T x ∈ W') → W ≤ W' → F b ≤ W → W' ≤ F a → (∀ j, a ≤ j → j < b → j ∉ J → W' ⊓ F j ≤ W ⊓ F j ⊔ F (j + 1)) → ∀ x ∈ W', Polynomial.aeval T (∏ j ∈ J, (Polynomial.X - Polynomial.C (lam j))) x ∈ W := by sorry
