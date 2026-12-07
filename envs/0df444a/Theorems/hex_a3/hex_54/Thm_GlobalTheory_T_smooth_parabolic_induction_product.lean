-- Prove2me | Theorems.hex_a3.hex_54.Thm_GlobalTheory_T_smooth_parabolic_induction_product
-- name    : GlobalTheory.T.smooth_parabolic_induction_product
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:00.874676+00:00
-- url     : https://prove2.me/theorems/a35418d8-3959-5ad8-a1f8-52817bab8105
-- title:
--   T: smooth parabolic induction product
-- statement:
--   The T construction uses the smooth parabolic induction product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothParabolicInductionProductStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothParabolicInductionProductStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c5.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothParabolicInductionProduct
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_46.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothParabolicInductionProductStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smooth_parabolic_induction_product : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {r t N : ℕ} (h : r + t = N) (π₁ : Representation ℂ (GL (Fin r) k) V) (π₂ : Representation ℂ (GL (Fin t) k) W), IsSmooth π₁ → IsSmooth π₂ → IsSmooth (sQ h π₁ π₂) := by sorry
