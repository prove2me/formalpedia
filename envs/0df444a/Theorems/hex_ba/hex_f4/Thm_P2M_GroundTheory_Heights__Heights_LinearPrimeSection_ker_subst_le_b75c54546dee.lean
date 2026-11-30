-- Prove2me | Theorems.hex_ba.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_ker_subst_le_b75c54546dee
-- name    : P2M_GroundTheory_Heights__Heights_LinearPrimeSection_ker_subst_le_b75c54546dee
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:41:24.50124+00:00
-- url     : https://prove2.me/theorems/baf4f732-2817-5c4e-a9a0-c63e75ae6574
-- title:
--   P2 M Ground Theory Heights  Heights Linear Prime Section ker subst le b75c54546dee: P2 M Ground Theory Heights  Heights Linear Prime Section ker subst le b75c54546dee
-- statement:
--   The P2 M Ground Theory Heights  Heights Linear Prime Section ker subst le b75c54546dee construction uses the P2 M Ground Theory Heights  Heights Linear Prime Section ker subst le b75c54546dee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L85-L87

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]
omit [Fintype T]

theorem P2M_GroundTheory_Heights__Heights_LinearPrimeSection_ker_subst_le_b75c54546dee {n : ℕ} (M : T → Fin (n + 2) → k) (c : T) (j₀ : Fin (n + 2)) (h : M c j₀ ≠ 0)
    (f : MvPolynomial (Option (Fin (n + 2))) k) (hf : subst M c j₀ f = 0) : f ∈ Ideal.span {ellForm M c} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinearPrimeSection».«ker_subst_le» := P2M_GroundTheory_Heights__Heights_LinearPrimeSection_ker_subst_le_b75c54546dee
